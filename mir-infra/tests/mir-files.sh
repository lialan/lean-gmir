#!/bin/sh
# Exercise unmodified llc output with the standalone differ and checker.
set -euf
case ${1:-} in
  ''|--generic|--all|--outside|--translator|--stops|--legalizer|--regbank|--passes|--opcodes) ;;
  *) echo "usage: $0 [--generic|--all|--outside|--translator|--stops|--legalizer|--regbank|--passes|--opcodes]" >&2; exit 2 ;;
esac
suite=${1:-}
work=
case "$suite" in
  --generic|--all) expected_count=195 ;;
esac
if [ "$suite" = --generic ]; then
  # Reserve stdout for one result, including on setup and parse failures.
  exec 3>&1 >&2
  parsed_pairs=0
  all_parsed=false
fi
finish() {
  status=$?
  if [ "$suite" = --generic ]; then
    passed=false
    if [ "$status" = 0 ]; then passed=true; fi
    printf '{"allParsed":%s,"parsedPairs":%d,"expectedPairs":%d,"replayPassed":%s}\n' \
      "$all_parsed" "$parsed_pairs" "$expected_count" "$passed" >&3
  fi
  if [ -n "$work" ]; then rm -rf "$work"; fi
}
trap finish EXIT
cd "$(dirname "$0")/.."
bin=$(cd "${MIR_BUILD:-../.build/mir}" && pwd)
llvm=$(cd "${LLVM_ROOT:-../.build/llvm}" && pwd)
tests=$llvm/src/llvm/test/CodeGen
scripts=$PWD/tests
llc=$llvm/out/bin/llc
extra=${MIR_EXTRA_LLC:-$llc}
export LC_ALL=C
work=$(mktemp -d)
cd "$work"

count=0
failed=0
empty=0
expected_failed=
prefix=
jobs=
errors=0
stopped=
case "$suite" in
  --stops|--translator) stopped=yes ;;
esac
coverage=
prep=

# Keep each pair isolated, then report failures in input order. A bad
# endpoint must not hide later diagnostics or leave stale files for reuse.
finish_batch() {
  test -n "$jobs" || return 0
  for job in $jobs; do
    dir=${job%:*}
    if ! wait "${job#*:}"; then
      echo "Failed pair $dir" >&2
      cat "$dir/log" >&2
      errors=$((errors + 1))
      continue
    fi
    if test -f "$dir/failedISel"; then
      failed=$((failed + 1))
      cat "$dir/log"
    fi
    if test -f "$dir/empty"; then empty=$((empty + 1)); fi
    if test "$suite" = --opcodes; then cat "$dir/seen" >>seen; fi
  done
  jobs=
  echo "Checked $count pairs ($errors errors)"
}

prepare_input() {
  case "$prep" in
    *.ll)
      echo "split-file $input parts"
      "$llvm/out/bin/split-file" "$input" parts
      if test "$file" = AArch64/stack_guard_remat; then
        cat parts/a.ll parts/pic.ll >parts/b.ll
      fi
      input=parts/$prep ;;
    "opt "*)
      echo "$prep $input -o input.ll"
      "$opt" ${prep#opt } "$input" -o input.ll
      input=input.ll ;;
    none|debug|reimport|selected-*) ;;
    *)
      echo "sed $prep $input >input.ll"
      sed "$prep" "$input" >input.ll
      input=input.ll ;;
  esac
}

check_pair() {
  count=$((count + 1))
  if test "$suite" = --passes; then
    printf '%s %s\n' "$2" "$coverage" >>cases
  fi
  mkdir "$count"
  (
    cd "$count"
    stage=$1
    file=$2
    shift 2
    input=$tests/$file.ll
    if test -n "$prep"; then
      case "$file" in
        BPF/*|M68k/*|PowerPC/*|SPIRV/*|WebAssembly/*) llc=$extra ;;
      esac
      prepare_input
    fi
    abort=1
    if test -n "$expected_failed"; then
      abort=2
      set -- "$@" -pass-remarks-missed=gisel
    fi
    # Explicit stops preserve the selector requested by the RUN line.
    if test -z "$stopped"; then
      set -- -global-isel -global-isel-abort="$abort" "$@"
    fi
    for side in before after; do
      stop=-stop-$side=$stage
      case "$prep:$side" in
        selected-*:before) stop=-stop-before=instruction-select ;;
        selected-before:after) stop=-stop-before=$stage ;;
        selected-trace:after) set -- "$@" "-print-after=$stage" ;;
      esac
      echo "$llc $* $stop $input -o $side.mir"
      if test "$prep:$side" = selected-trace:after; then
        "$llc" "$@" "$stop" "$input" -o "$side.mir" 2>trace || { cat trace; exit 1; }
      else
        "$llc" "$@" "$stop" "$input" -o "$side.mir"
      fi
    done
    check_output
    if test -n "$stopped"; then
      # Only split the validated FileCheck options from global-isel-inputs.py.
      if test -n "$before_check"; then
        "$llvm/out/bin/FileCheck" "$tests/$file.ll" $before_check <before.mir
      fi
      checked=rebuilt.mir
      case "$prep" in
        selected-*)
          # Simplified MIR omits the original false flag.
          grep '^name:' before.mir >names
          grep '^name:' rebuilt.mir | diff -u names -
          if grep -q '^selected: *true' before.mir ||
             test "$(grep -c '^selected: *true' rebuilt.mir)" -ne "$(wc -l <names)"; then
            echo "missing instruction selection transition in $file" >&2
            exit 1
          fi
          if test "$prep" = selected-trace; then checked=trace; fi ;;
      esac
      if test "$prep" = reimport; then
        checked=checked.mir
        "$llc" -x mir -march=aarch64 -run-pass=none -o "$checked" rebuilt.mir
      fi
      if test "$prep" = debug; then
        # The trace needs assertions. The locations are also visible in MIR.
        test "$(grep -Ec ' (G_STORE|G_LOAD|COPY|RET_ReallyLR) .*debug-location !' "$checked")" = 4
      elif test -n "$after_check"; then
        "$llvm/out/bin/FileCheck" "$tests/$file.ll" $after_check <"$checked"
      fi
    fi
    case "$file" in
      Generic/ret42)
        if test "$stage" = reg-bank-select; then
          # Reversing this change drops a whole field including its lines.
          PATH=/missing "$bin/mir" diff-mir after.mir before.mir >reverse.json
          PATH=/missing "$bin/mir-check" check-mir after.mir reverse.json before.mir
          sed 's/regBankSelected: true/regBankSelected: lost/' reverse.json >wrong.json
          expect_diagnostic "$bin/mir-check" apply-mir after.mir wrong.json
          jq -e '.code == "INVALID_DELTA" and .op == "drop" and
                 .path == ["functions","main","regBankSelected"] and
                 .valuePath == .path + [0] and
                 .valueOffset == ("regBankSelected: " | length) and
                 [.expectedByte,.actualByte] == ("lt" | explode)' location >/dev/null
          check_file_location old after.mir regBankSelected: true
        elif test "$stage" = ir-translator; then
          sed 's/G_CONSTANT/G_SUB/' delta.json >wrong.json
          expect_diagnostic "$bin/mir-check" check-mir before.mir wrong.json after.mir
          jq -e --slurpfile diag location '
            $diag[0] as $d | .edits[$d.edit] as $e |
            $d.reason == "reconstruction digest" and $d.path == $e.path and
            $d.path[1:3] == ["main", "body"] and $d.op == "insert" and
            $d.valueOffset == ($e.new | index("CONSTANT")) and
            [$d.expectedByte, $d.actualByte] == ("CS" | explode)
          ' delta.json >/dev/null
          check_file_location new after.mir G_CONSTANT CONSTANT
          # A misspelled field fails before the final line index is read.
          jq -cS '.edits[0].path[2] = "bdy"' delta.json >wrong.json
          expect_diagnostic "$bin/mir-check" apply-mir before.mir wrong.json
          jq -e '.reason == "missing parent" and .edit == 0 and
                 .path == ["functions","main","bdy",1] and .pathIndex == 2 and
                 (has("arraySize") | not)' location >/dev/null
          # Moving the register replacement before independent body edits
          # preserves the result but violates canonical edit order.
          jq -cS '.edits |= (.[4:5] + .[0:4] + .[5:])' delta.json >wrong.json
          expect_diagnostic "$bin/mir-check" apply-mir before.mir wrong.json
          jq -e '.reason == "noncanonical delta" and .edit == 0 and
                 .op == "replace" and .path == ["functions","main","registers",0] and
                 .expectedOp == "insert" and .expectedPath == ["functions","main","body",1] and
                 .deltaPath == ["edits",0,"path",2]' location >/dev/null
          # Skipping one insertion leaves a gap before the next body line.
          jq -cS 'del(.edits[1])' delta.json >wrong.json
          expect_diagnostic "$bin/mir-check" apply-mir before.mir wrong.json
          jq -e '.reason == "non-tail insert" and .edit == 1 and
                 .path == ["functions","main","body",3] and
                 .pathIndex == 3 and .arraySize == 2' location >/dev/null
          PATH=/missing "$bin/mir" diff-mir after.mir before.mir >reverse.json
          sed '/^    RET_ReallyLR/d' after.mir >wrong.mir
          expect_diagnostic "$bin/mir-check" apply-mir wrong.mir reverse.json
          jq -e '.reason == "old digest" and .function == "main" and
                 .missingOldPath == ["functions","main","body",4] and
                 (has("oldOffset") or has("edit") | not)' location >/dev/null
          # YAML can fold an indented key into the preceding function name.
          sed 's/^alignment:/ alignment:/' after.mir >wrong.mir
          expect_diagnostic "$bin/mir" diff-mir before.mir wrong.mir
          jq -e '.code == "INVALID_MIR_FILE" and .function == "main" and
                 .column == 11 and (.sourceLine | startswith(" alignment:")) and
                 .field == null and (has("path") | not)' location >/dev/null
          # A corrupt key after a scalar, list or mapping is not part of it.
          for key in selected liveins fixedStack body; do
            sed "s/^$key:/@$key:/" after.mir >wrong.mir
            expect_diagnostic "$bin/mir" diff-mir before.mir wrong.mir
            jq -e --arg key "$key" '
              .code == "INVALID_MIR_FILE" and .function == "main" and
              .column == 1 and (.sourceLine | startswith("@" + $key + ":")) and
              .field == null and (has("fieldOffset") or has("fieldLine") or has("path") | not)
            ' location >/dev/null
          done
        fi ;;
      Generic/BasicInstrs)
        if test "$stage" = legalizer; then
          # A single damaged opcode in the delta must identify the old line.
          sed 's/G_SREM/G_UREM/' delta.json >wrong.json
          expect_diagnostic "$bin/mir-check" apply-mir before.mir wrong.json
          jq -e --slurpfile diag location '
            $diag[0] as $d | .edits[$d.edit] as $e |
            $d.code == "INVALID_DELTA" and $d.path == $e.path and
            $d.path[1:3] == ["srem", "body"] and
            $d.valueOffset == ($e.old | index("SREM")) and
            [$d.expectedByte, $d.actualByte] == ("US" | explode)
          ' delta.json >/dev/null
          check_file_location old before.mir G_SREM SREM
          # The same conflict in the input file must fail before application.
          sed 's/G_SREM/G_UREM/' before.mir >wrong.mir
          expect_diagnostic "$bin/mir-check" apply-mir wrong.mir delta.json
          jq -e --slurpfile diag location '
            $diag[0] as $d | .edits[$d.edit] as $e |
            $d.reason == "old digest" and $d.expectedDigest == .before and
            $d.path == $e.path and $d.path[1:3] == ["srem", "body"] and
            [$d.expectedByte, $d.actualByte] == ("SU" | explode)
          ' delta.json >/dev/null
          check_file_location old wrong.mir G_UREM UREM
        fi ;;
      ../DebugInfo/AArch64/fake-use-global-isel)
        grep -q ' FAKE_USE %0(i32), debug-location !' rebuilt.mir ;;
      ../DebugInfo/AArch64/pr40709)
        grep -q ' DBG_VALUE %0(p0), 0, !' rebuilt.mir ;;
      ../DebugInfo/X86/debug_value_list_selectiondag)
        if test -z "$stopped"; then
          "$llvm/out/bin/FileCheck" "$tests/$file.ll" --check-prefixes=CHECK,GLOBAL <rebuilt.mir
        fi ;;
      ../DebugInfo/X86/dont-drop-dbg-assigns-in-isels|SPIRV/debug-info/debug-value-postlegalizer-order)
        if test -z "$stopped"; then
          "$llvm/out/bin/FileCheck" "$tests/$file.ll" <rebuilt.mir
        fi ;;
      SPIRV/passes/translate-aggregate-uaddo)
        # -print-after annotates operands differently from serialized MIR.
        case "$stage" in
          ir-translator)
            grep -q ' = G_PHI ' rebuilt.mir
            grep -q ' = G_UADDO ' rebuilt.mir
            grep -q ' FAKE_USE ' rebuilt.mir ;;
          spirv-prelegalizer)
            "$llvm/out/bin/FileCheck" "$tests/$file.ll" --check-prefix=CHECK-PRE <rebuilt.mir ;;
          instruction-select)
            grep -q ' = OpIAddCarryS ' rebuilt.mir
            test "$(grep -c ' = OpCompositeExtract ' rebuilt.mir)" = 2 ;;
        esac ;;
      SPIRV/pointers/global-vars-untyped)
        # The new global moves the two separators ahead of the first function.
        if test -z "$stopped"; then
          "$llvm/out/bin/FileCheck" "$tests/$file.ll" <rebuilt.mir
        fi
        jq -e '[.edits[] | select(.path[0] == "prefix" and .op == "insert") |
                   .new] == ["...\n", "---\n"]' delta.json >/dev/null ;;
      ARM/2009-08-31-LSDA-Name) check_location 1 '"\u0001-[MyFunction Name:]"' ;;
      AArch64/cgdata-no-merge-unnamed)
        check_location 2 '"#1"'
        check_field body 's/://'
        check_field frameInfo 's/://'
        check_field registers 's/:/: [/' ;;
    esac
    if test -n "$prefix"; then
      # A damaged body key must not point at the preceding machineFunctionInfo.
      sed '1,/^body:/s/^body:/body /' after.mir >wrong.mir
      expect_diagnostic "$bin/mir-check" check-mir before.mir delta.json wrong.mir
      jq -e '.code == "MIR_ENDPOINT_MISMATCH" and .column == 5 and
             .path == ["functions","byte_arg_ret_b32","body",0] and
             .rebuiltPath == .path' location >/dev/null
      # Truncate at a line boundary. Only the rebuilt side has a block label.
      sed '/^body:/q' after.mir >wrong.mir
      expect_diagnostic "$bin/mir-check" check-mir before.mir delta.json wrong.mir
      jq -e '.code == "MIR_ENDPOINT_MISMATCH" and .expectedByte == null and
             .rebuiltPath == ["functions","byte_arg_ret_b32","body",1]' location >/dev/null
      "$llvm/out/bin/FileCheck" "$tests/$file.ll" --check-prefix="$prefix" <rebuilt.mir
    fi
    if test "$suite" = --opcodes; then inventory; fi
  ) >"$count/log" 2>&1 &
  jobs="$jobs $count:$!"
  if [ $((count % 25)) = 0 ]; then finish_batch; fi
}

check_file_location() {
  awk -v pattern="$3" -v token="$4" '
    index($0, pattern) { print NR, index($0, token), offset + index($0, token) - 1; exit }
    { offset += length + 1 }
  ' "$2" >expected
  jq -r --arg side "$1" '
    [.[$side+"Line"],.[$side+"Column"],.[$side+"Offset"]] | join(" ")
  ' location >actual
  diff -u expected actual
}

expect_diagnostic() {
  status=0
  PATH=/missing "$@" >out 2>error || status=$?
  cat error
  test "$status" = 2
  test ! -s out
  sed -n 's/^mir-diagnostic: //p' error >location
  test "$(wc -l <location)" -eq 1
}

# Corrupt a single instruction in the independent file. The diagnostic
# must name the same function and line as the original edit, even for
# escaped symbols and the second of two anonymous functions.
check_location() {
  awk -v target="$1" '/^name:/ { ++fn }
      fn == target && sub(/G_CONSTANT/, "G_INVALID") { target = -1 }
      { print }' after.mir >wrong.mir
  expect_diagnostic "$bin/mir-check" check-mir before.mir delta.json wrong.mir
  jq -e --argjson key "$2" --slurpfile diag location '
    $diag[0] as $d | $d.code == "MIR_ENDPOINT_MISMATCH" and
    $d.function == $key and ($d.sourceLine | contains("G_INVALID")) and
    any(.edits[]; .path == $d.path and .path[1] == $d.function and
        .path[2] == "body" and .new == (($d.sourceLine | sub("G_INVALID"; "G_CONSTANT")) + "\n"))
  ' delta.json >/dev/null
}

# Corrupt only the first header. LLVM reports the unterminated register
# list at liveins, but the field path must still point back to registers.
check_field() {
  line=$(awk -v key="$1:" '$1 == key {print NR; exit}' after.mir)
  test -n "$line"
  sed "${line}$2" after.mir >wrong.mir
  expect_diagnostic "$bin/mir" diff-mir before.mir wrong.mir
  jq -e --arg field "$1" --argjson start "$line" '
    .code == "INVALID_MIR_FILE" and .side == "new" and
    .path == ["functions","#0",$field] and .fieldLine == $start and
    (if $field == "registers" then
       .line > $start and .sourceLine == "liveins:" and .offset > .fieldOffset
     else
       .line == $start and .offset == .fieldOffset and (.reason | startswith("missing"))
     end)
  ' location >/dev/null
}

check_output() {
  PATH=/missing "$bin/mir" diff-mir before.mir after.mir >delta.json
  # diff-mir has read both endpoints. Track this separately from apply and cmp.
  case "$suite:$file" in
    --generic:Generic/*|--all:Generic/*)
      printf '%s\n' "${input#"$tests/"}" >parsed ;;
  esac
  if test -n "$expected_failed"; then
    if grep -q '^failedISel: *true' before.mir; then
      echo "unexpected failedISel before $stage in $file" >&2
      exit 1
    fi
    awk '/^name:/ {fn=$2} /^failedISel: +true/ {print fn}' after.mir >failedISel
    printf '%s\n' $expected_failed >expected
    diff -u expected failedISel
  elif grep -Eq '^failedISel: +true' before.mir after.mir; then
    echo "unexpected failedISel in $file" >&2
    exit 1
  fi
  if test "$file" = AArch64/GlobalISel/fallback-nofastisel ||
     test "$file" = AArch64/GlobalISel/no-neon-no-fp ||
     test "$file" = AArch64/GlobalISel/optnone-sme ||
     test "$file" = AArch64/sme-non-lazy-save-za ||
     test "$file" = PowerPC/GlobalISel/fconstant-unsupported; then
    # IRTranslator declines these functions before emitting any instructions.
    jq -e --rawfile names failedISel '
      ([.edits[].path] == ($names | split("\n") | map(select(length > 0)) |
                           sort | map(["functions",.,"failedISel",0]))) and
      all(.edits[]; .op == "replace" and (.old | endswith(" false\n")) and
                    (.new | endswith(" true\n")))
    ' delta.json >/dev/null
  elif test "$coverage" = flag; then
    # Without virtual registers the only change is the bank selection flag.
    jq -e --argjson functions "$(grep -c '^name:' before.mir)" '
      (.edits | length) == $functions and $functions > 0 and
      all(.edits[]; .path[2] == "regBankSelected" and .op == "replace" and
                    (.old | endswith(" false\n")) and (.new | endswith(" true\n")))
    ' delta.json >/dev/null
  elif test -n "$coverage"; then
    # Simplified MIR omits false flags. Register bank selection must add
    # the field and change the class of a previously unassigned register.
    jq -e --arg stage "$stage" --argjson functions "$(grep -c '^name:' before.mir)" '
      def transition:
        if $stage == "legalizer" then
          .path[2] == "legalized" and .op == "replace" and
          (.old | endswith(" false\n")) and (.new | endswith(" true\n"))
        elif $stage == "instruction-select" then
          .path[2] == "selected" and .op == "insert" and
          .new == ["selected:        true\n"]
        else
          .path[2] == "regBankSelected" and .op == "insert" and
          .new == ["regBankSelected: true\n"]
        end;
      $functions > 0 and
      (($stage | endswith("-combiner")) or
       ([.edits[] | select(transition)] | length == $functions)) and
      ($stage != "reg-bank-select" or any(.edits[];
        .path[2] == "registers" and .op == "replace" and
        (.old | contains("class: _")) and (.new | contains("class: _") | not)))
    ' delta.json >/dev/null || {
      echo "missing $stage transition in $file" >&2
      exit 1
    }
    inventory
    if test "$coverage" = copy; then
      test ! -s seen && grep -q ' = COPY ' changes || {
        echo "expected COPY edits without generic instructions in $file" >&2
        exit 1
      }
    elif ! test -s seen; then
      echo "missing generic instruction edit in $file" >&2
      exit 1
    fi
  elif grep -q '^name:' after.mir; then
    if ! jq -e 'any(.edits[]; .path[0]=="functions" and .path[2]=="body")' delta.json >/dev/null; then
      if test "$suite" = --stops && cmp -s before.mir after.mir; then
        jq -e '.edits == []' delta.json >/dev/null
        touch unchanged
      elif test "$suite" = --stops && test "$stage" = legalizer; then
        # With -simplify-mir the new flag also shifts field order.
        jq -e --argjson functions "$(grep -c '^name:' before.mir)" '
          [.edits[] | select(.path[0] != "order")] |
          length == $functions and $functions > 0 and
          all(.[]; .path[2] == "legalized" and
              ((.op == "replace" and (.old | endswith(" false\n")) and
                (.new | endswith(" true\n"))) or
               (.op == "insert" and .new == ["legalized:       true\n"])))
        ' delta.json >/dev/null
        touch flag
      else
        echo "missing machine body edit in $file" >&2
        exit 1
      fi
    fi
  else
    touch empty
  fi
  # Document markers may move within the IR prefix but must never become
  # part of a machine function field, even when -simplify-mir omits its body.
  if grep -Eq '"(\.\.\.|---)\\n"' delta.json; then
    jq -e 'all(.edits[] | select(.path[0] == "functions") |
               (.old,.new) | .. | strings; . != "...\n" and . != "---\n")' \
      delta.json >/dev/null || {
      echo "unexpected document marker edit in $file" >&2
      exit 1
    }
  fi
  if ! PATH=/missing "$bin/mir-check" apply-mir before.mir delta.json >rebuilt.mir ||
     ! cmp after.mir rebuilt.mir; then
    # Consult the independent endpoint for diagnostics only.
    PATH=/missing "$bin/mir-check" check-mir before.mir delta.json after.mir
    exit 1
  fi
}

case "$suite" in
--opcodes|--legalizer|--regbank|--passes)
  # Only count instructions carried by actual body edits. The embedded IR
  # and instructions common to both sides must not inflate coverage.
  inventory() {
    jq -jr '.edits[] | select(.path[0]=="functions" and .path[2]=="body")
            | (.old,.new) | .. | strings' delta.json >changes
    sed -nE 's/^( +|.* = )([a-z][-a-z0-9]* )*(G_[A-Z0-9_]+)( .*)?$/\3/p' changes >>seen
  }
  sets=${suite#--}
  if test "$suite" = --passes; then sets="legalizer regbank"; fi
  if test "$suite" != --opcodes; then coverage=generic; fi
  for set_name in $sets; do
    while read -r pass name flags; do
      # The checked-in arguments are whitespace-separated, with no shell syntax.
      check_pair "$pass" "$name" $flags
    done <"$scripts/mir-$set_name.txt"
  done
  if test "$suite" = --passes; then
    # Exercise each remaining translated Generic input at one later boundary.
    triple=-mtriple=aarch64-linux-gnu
    for name in 2010-11-04-BigByval expand-experimental-reductions; do
      check_pair aarch64-prelegalizer-combiner Generic/"$name" "$triple" -simplify-mir
    done
    check_pair aarch64-O0-prelegalizer-combiner Generic/dag-combine-ossfuzz-crash "$triple" -O0 -simplify-mir
    for name in trap multiple-return-values-cross-block-with-invoke; do
      check_pair instruction-select Generic/"$name" "$triple" -O0 -simplify-mir
    done
    # Stop before fallback and verify every failed function by name.
    expected_failed=test2
    check_pair legalizer Generic/2009-04-28-i128-cmp-crash "$triple" -O0
    expected_failed=test_frexp
    check_pair legalizer Generic/fp128-math-libcalls "$triple" -O0
    expected_failed=$(awk 'BEGIN {for (i=129; i<=248; ++i) print "i" i "_ls"}')
    check_pair legalizer Generic/APIntLoadStore "$triple" -O0
    expected_failed=
    coverage=copy
    for name in annotate denormal-fp-math-cl-opt; do
      check_pair reg-bank-select Generic/"$name" "$triple" -O0 -simplify-mir
    done
    coverage=flag
    for name in 2010-ZeroSizedArg asm-large-immediate assume donothing \
                empty-insertvalue inline-asm-special-strings reloc-none; do
      check_pair reg-bank-select Generic/"$name" "$triple"
    done
  fi
  finish_batch
  test "$errors" = 0
  if [ "$suite" != --opcodes ]; then
    case "$suite" in
      --legalizer) test "$count" = 126 ;;
      --regbank) test "$count" = 39 ;;
      --passes)
        test "$count:$failed" = 182:3
        test "$(cut -d' ' -f1 cases | sort -u | wc -l)" -eq "$count"
        echo "Reconstructed $count distinct Generic inputs ($failed with failedISel)"
        cut -d' ' -f2 cases | sort | uniq -c
        exit 0 ;;
    esac
    echo "Reconstructed $count LLVM MIR pairs with generic instruction edits (${suite#--})"
    exit 0
  fi
  sed -nE 's/^HANDLE_TARGET_OPCODE\((G_[A-Z0-9_]+)\)$/\1/p' \
    "$llvm/src/llvm/include/llvm/Support/TargetOpcodes.def" | sort -u >defined
  sort -u seen >observed
  comm -23 defined observed >missing
  echo "Missing from .ll body edits of $count pairs"
  cat missing
  test "$count" = 54
  test "$(wc -l <defined)" -eq 283
  test "$(cat missing)" = G_INSERT

  # The .ll corpus does not expose G_INSERT at a pass boundary. Keep the
  # upstream MIR test separate and use llc to print both endpoints.
  file=AArch64/GlobalISel/select-insert-extract.mir
  echo "$file instruction-select"
  for pass in none instruction-select; do
    side=before
    if [ "$pass" = instruction-select ]; then side=after; fi
    "$llvm/out/bin/llc" -mtriple=aarch64-- -global-isel-abort=1 \
      -run-pass="$pass" "$tests/$file" -o "$side.mir"
  done
  check_output
  "$llvm/out/bin/FileCheck" "$tests/$file" <rebuilt.mir
  inventory
  sort -u seen >observed
  comm -23 defined observed >missing
  test ! -s missing
  echo "All 283 generic opcodes in body edits including the MIR supplement"
  exit 0 ;;
esac

prep=none
if [ "$suite" = --all ] || [ "$suite" = --outside ] || [ -n "$stopped" ]; then
  "$extra" --version >targets
  test -n "$stopped" || test -x "$llvm/out/bin/split-file" || {
    echo "Build split-file in $llvm/out first." >&2
    exit 1
  }
  grep -F -- "$(cat "$llvm/source-pin")" targets || {
    echo "Wrong LLVM revision in $extra" >&2
    exit 1
  }
  targets="bpf m68k ppc32 spirv wasm32"
  if [ "$suite" = --outside ]; then targets=spirv; fi
  if [ "$suite" = --stops ]; then targets=m68k; fi
  for target in $targets; do
    grep -qw "$target" targets || {
      echo "Missing $target in $extra. Set MIR_EXTRA_LLC for the extra targets." >&2
      exit 1
    }
  done
  PYTHONPATH="$llvm/src/llvm/utils/lit" python3 -S "$scripts/global-isel-inputs.py" "$tests" "$suite" >global
fi

# Some LLVM tests intentionally produce no usable MIR. Verify their
# diagnostics separately and never count them as reconstructed pairs.
check_rejection() {
  check_file=$1
  input=$tests/$check_file
  check_prefix=$2
  shift 2
  echo "$input expected llc rejection"
  prepare_input
  status=0
  "$llvm/out/bin/llc" "$@" "$input" -o /dev/null 2>error || status=$?
  if [ "$status" != 1 ]; then
    cat error >&2
    echo "expected llc exit 1 for $check_file, got $status" >&2
    exit 1
  fi
  "$llvm/out/bin/FileCheck" "$tests/$check_file" --check-prefix="$check_prefix" <error
}

check_global() {
  rejected=0
  while IFS='|' read -r file prep expected_failed flags; do
    case "$expected_failed" in
      reject:*)
        check_rejection "$file.ll" "${expected_failed#reject:}" \
          -global-isel -global-isel-abort=1 -filetype=null $flags
        rejected=$((rejected + 1)) ;;
      *) check_pair ir-translator "$file" $flags ;;
    esac
  done <global
}

if [ "$suite" = --generic ] || [ "$suite" = --all ]; then
  pin=37a1706d0eac1774701a0a44d9fb4fa542f56fde
  "$llc" --version >version
  grep -F -- "gmir-$pin" version || {
    echo "Expected LLVM revision $pin in $llc" >&2
    exit 1
  }
  # Compare paths before launching llc so the diff names any missing test.
  (cd "$tests" && find Generic -type f -name '*.ll') >paths
  sort paths >inputs
  diff -u "$scripts/mir-generic.txt" inputs
fi

if test -n "$stopped"; then
  opt=${MIR_OPT:-$llvm/out/bin/opt}
  not=${MIR_NOT:-$llvm/out/bin/not}
  if test "$suite" = --translator; then
    test -x "$opt" && test -x "$not" || {
      echo "Build opt and not in $llvm/out or set MIR_OPT and MIR_NOT." >&2
      exit 1
    }
    "$opt" --version | grep -F -- "$(cat "$llvm/source-pin")"
  fi
  rejected=0
  debug=0
  ulimit -c 0
  while IFS='|' read -r file stage prep before_check after_check flags; do
    if test "$prep" = crash; then
      echo "$file expected llc failure at $stage with $flags"
      "$not" --crash "$llc" $flags "-stop-after=$stage" "$tests/$file.ll" -o - >error 2>&1
      "$llvm/out/bin/FileCheck" "$tests/$file.ll" $after_check <error
      rejected=$((rejected + 1))
      continue
    fi
    if test "$prep" = debug; then
      echo "$file checking MIR only (debug trace requires assertions)"
      debug=$((debug + 1))
    fi
    check_pair "$stage" "$file" $flags
  done <global
  expected_count=357
  if test "$suite" = --translator; then
    expected_count=292
    test "$rejected:$debug" = 8:1
    echo "Verified $rejected expected LLVM rejections"
  fi
  expected_failures=0
  expected_empty=0
elif [ "$suite" = --outside ]; then
  check_global
  test "$rejected" = 16
  echo "Verified $rejected expected LLVM rejections"
  # These RUN lines use a target-specific stop or -print-after.
  prep=none
  expected_failed=
  check_pair spirv-postlegalizer SPIRV/debug-info/debug-value-postlegalizer-order \
    -O0 -mtriple=spirv64-unknown-unknown --spirv-ext=+SPV_KHR_non_semantic_info
  for pass in ir-translator spirv-prelegalizer instruction-select; do
    check_pair "$pass" SPIRV/passes/translate-aggregate-uaddo -O0 -mtriple=spirv64-unknown-unknown
  done
  expected_count=1221
  expected_failures=21
  expected_empty=1
else
  for triple in aarch64-linux-gnu amdgpu6.00--mesa-mesa3d x86_64-linux-gnu; do
    case "$triple" in
      aarch64*) prefix=AARCH64 ;;
      amdgpu*) prefix=AMDGPU ;;
      x86*) prefix=X86 ;;
    esac
    check_pair ir-translator Generic/GlobalISel/irtranslator-byte-type -O0 -mtriple="$triple"
  done
  prefix=
fi

if [ "$suite" = --generic ] || [ "$suite" = --all ]; then
  while IFS= read -r name; do
    expected_failed=
    set -- -mtriple=aarch64-linux-gnu
    case "$name" in
      Generic/GlobalISel/irtranslator-byte-type.ll) continue ;;
      Generic/fast-math-flags.ll)
        check_rejection "$name" CHECK
        printf '%s\n' "$name" >rejected
        continue ;;
      Generic/cfi-sections.ll) set -- -mtriple=arm-linux -mcpu=cortex-a7 -mattr=v7 ;;
      # Stop at IRTranslator and require the failedISel flag in the output.
      Generic/2007-04-27-InlineAsm-X-Dest.ll|Generic/2007-04-27-LargeMemObject.ll)
        expected_failed=test
        set -- -mtriple=x86_64-unknown-linux-gnu -no-integrated-as ;;
      Generic/machine-function-splitter.ll) expected_failed=foo20 ;;
      Generic/overloaded-intrinsic-name.ll)
        expected_failed="test_iAny test_fAny test_aAny test_vAny test_struct test_literal_struct test_i32_struct test_broken_names" ;;
      *) if grep -q '^target triple = "x86_64' "$tests/$name"; then
           set -- -mtriple=x86_64-unknown-linux-gnu
         fi ;;
    esac
    check_pair ir-translator "${name%.ll}" "$@"
  done <inputs
  finish_batch
  # The byte-type test runs on three targets. Count its source only once.
  find . -name parsed -exec cat {} + >pairs
  parsed_pairs=$(wc -l <pairs)
  sort -u pairs >sources
  sort sources rejected >covered
  diff -u inputs covered
  test "$parsed_pairs" -eq "$expected_count"
  all_parsed=true
  test "$errors" = 0
  echo "Generic: $(wc -l <covered) .ll inputs, $(wc -l <sources) reconstructed, 1 expected rejection"
  expected_failures=4
  expected_empty=7
  if [ "$suite" = --all ]; then
    test "$count:$failed:$empty" = "$expected_count:$expected_failures:$expected_empty"
    check_global
    expected_count=1267
    expected_failures=24
  fi
elif [ "$suite" != --outside ] && [ -z "$stopped" ]; then
  check_pair ir-translator ARM/2009-08-31-LSDA-Name -mtriple=arm-apple-darwin9
  check_pair ir-translator AArch64/cgdata-no-merge-unnamed -mtriple=aarch64
  check_pair ir-translator Generic/DbgValueAggregate -mtriple=aarch64 -O0
  for level in -O0 -O3; do
    check_pair ir-translator Generic/allow-check -mtriple=aarch64 "$level" -fast-isel=0
  done
  check_pair ir-translator ../DebugInfo/AArch64/fake-use-global-isel -O2 -mtriple=aarch64--linux-gnu
  check_pair ir-translator ../DebugInfo/AArch64/pr40709 -mtriple=aarch64-linux-gnu
  check_pair ir-translator ../DebugInfo/X86/debug_value_list_selectiondag \
    -start-after=codegenprepare -experimental-debug-variable-locations=false
  check_pair ir-translator ../DebugInfo/X86/dont-drop-dbg-assigns-in-isels -start-after=codegenprepare
  check_pair ir-translator AArch64/GlobalISel/arm64-irtranslator-switch -mtriple=aarch64 \
    -aarch64-min-jump-table-entries=4 -O0 -aarch64-enable-atomic-cfg-tidy=0 -simplify-mir
  check_pair ir-translator AArch64/GlobalISel/irtranslator-debug-instr-metadata -mtriple=aarch64 -simplify-mir
  check_pair ir-translator AMDGPU/GlobalISel/irtranslator-invariant -mtriple=amdgpu6.00 -simplify-mir
  check_pair ir-translator RISCV/GlobalISel/irtranslator/vec-alu -mtriple=riscv32 -mattr=+v -simplify-mir
  check_pair ir-translator AArch64/GlobalISel/combine-ctls-debug -mtriple=aarch64
  check_pair ir-translator AArch64/GlobalISel/arm64-callingconv-ios -O0
  check_pair ir-translator AArch64/GlobalISel/sve-load-store -mtriple=aarch64 -mattr=+sve -aarch64-enable-gisel-sve=1
  check_pair ir-translator MIR/AArch64/unnamed-stack -march=aarch64 -O0
  check_pair ir-translator AMDGPU/GlobalISel/inline-asm -mtriple=amdgpu9.08-amd-amdhsa -O0
  check_pair ir-translator ARM/GlobalISel/arm-irtranslator -mtriple=arm-unknown -mattr=+vfp2,+v4t
  check_pair ir-translator Mips/GlobalISel/irtranslator/aggregate_struct_return -O0 -mtriple=mipsel-linux-gnu
  check_pair ir-translator Mips/GlobalISel/irtranslator/big-endian -O0 -mtriple=mips-linux-gnu
  check_pair ir-translator X86/GlobalISel/bitinsert-bitextract -mtriple=x86_64-unknown-linux-gnu
  check_pair legalizer AArch64/GlobalISel/arm64-atomic-128 -mtriple=arm64-linux-gnu -verify-machineinstrs
  check_pair legalizer AMDGPU/GlobalISel/add.v2i16 -mtriple=amdgpu7.01-amd-amdpal
  check_pair legalizer AMDGPU/GlobalISel/atomic_load_flat -mtriple=amdgpu7.00-amd-amdhsa
  check_pair legalizer ARM/GlobalISel/arm-isel-divmod -mtriple=arm-gnueabi -mattr=+v6t2,+hwdiv-arm
  check_pair legalizer RISCV/GlobalISel/phi -mtriple=riscv32
  check_pair legalizer RISCV/GlobalISel/atomic-cmpxchg -mtriple=riscv32
  check_pair legalizer X86/GlobalISel/GV -mtriple=x86_64-linux-gnu -verify-machineinstrs
  check_pair legalizer X86/GlobalISel/add-ext -mtriple=x86_64-unknown-unknown
  expected_failed=empty
  check_pair ir-translator AArch64/GlobalISel/fallback-nofastisel -mtriple=aarch64_be-- -O0
  expected_failed="foo bar"
  check_pair ir-translator AArch64/GlobalISel/no-neon-no-fp -verify-machineinstrs
  expected_count=35
  expected_failures=2
  expected_empty=0
fi
finish_batch
test "$errors" = 0
if [ "$count:$failed:$empty" != "$expected_count:$expected_failures:$expected_empty" ]; then
  echo "Expected $expected_count pairs, $expected_failures failedISel, $expected_empty module-only" >&2
  echo "Observed $count pairs, $failed failedISel, $empty module-only" >&2
  exit 1
fi
if [ "$suite" = --stops ]; then
  unchanged=$(find . -name unchanged | wc -l)
  flags=$(find . -name flag | wc -l)
  echo "Observed $unchanged unchanged pairs and $flags flag-only pairs"
  test "$unchanged" -eq 5 && test "$flags" -eq 5 || exit 1
fi
if [ "$suite" = --all ] || [ -z "$suite" ]; then
  prep=none
  check_rejection AMDGPU/GlobalISel/inline-asm-mismatched-size.ll ERR \
    -global-isel -mtriple=amdgpu8.03 -filetype=null
fi
echo "Reconstructed $count LLVM MIR pairs ($failed failedISel, $empty module-only)"
