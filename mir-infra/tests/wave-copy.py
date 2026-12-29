"""Check interleaved VGPR copies, converged reads and SGPR writes."""
import json
from pathlib import Path
import subprocess
import sys


def read_any(name, after):
    varying = name == "any_varying"
    reg = "$vgpr0" if varying else "$sgpr0"
    bank = "vgpr" if varying else "sgpr"
    op = "G_SUB" if after and name == "any_changed" else "G_ADD"
    lines = [f"liveins: {reg}, $sgpr1", f"%0:{bank}(i32) = COPY {reg}",
             "%1:sgpr(i32) = COPY $sgpr1", "%2:vgpr(i32) = COPY %0(i32)",
             "%3:vgpr(i32) = COPY %1(i32)", f"%4:vgpr(i32) = {op} %2, %3"]
    if after:
        lines += ["%5:sgpr(i32) = G_AMDGPU_READANYLANE %4", "%6:vgpr(i32) = COPY %5(i32)"]
    src = "%6" if after else "%4"
    lines += [f"%7:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), {src}(i32)",
              "$sgpr0 = COPY %7(i32)", "SI_RETURN_TO_EPILOG implicit $sgpr0"]
    props = "legalized: true\nregBankSelected: true\n" if name != "any_unbanked" else ""
    return f"---\nname: {name}\n{props}body: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


def extended_read(name, after):
    lines = ["liveins: $sgpr0", "%0:sgpr(i32) = COPY $sgpr0",
             "%1:sgpr(i16) = G_TRUNC %0(i32)"]
    if after:
        lines += ["%2:vgpr(i16) = COPY %1(i16)", "%3:vgpr(i32) = G_ANYEXT %2(i16)",
                  "%4:sgpr(i32) = G_AMDGPU_READANYLANE %3"]
        if name == "shared_word":
            lines += ["%5:sgpr(i32) = G_AMDGPU_READANYLANE %3",
                      "%6:sgpr(i32) = G_OR %4, %5"]
        else:
            lines += ["%6:sgpr(i32) = COPY %4(i32)"]
        if name == "high_word":
            lines += ["%7:sgpr(i32) = G_CONSTANT i32 16",
                      "%8:sgpr(i32) = G_LSHR %6, %7(i32)"]
        else:
            lines += ["%7:sgpr(i32) = G_CONSTANT i32 3", "%9:sgpr(i16) = G_TRUNC %6(i32)",
                      "%10:sgpr(i32) = G_SEXT %9(i16)", "%8:sgpr(i32) = G_ASHR %10, %7(i32)"]
        lines += ["%11:sgpr(i16) = G_TRUNC %8(i32)"]
    else:
        lines += ["%7:sgpr(i16) = G_CONSTANT i16 3", "%11:sgpr(i16) = G_ASHR %1, %7(i16)"]
    lines += ["%12:sgpr(i32) = G_ANYEXT %11(i16)", "%13:vgpr(i32) = COPY %12(i32)",
              "%14:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %13(i32)",
              "$sgpr0 = COPY %14(i32)", "SI_RETURN_TO_EPILOG implicit $sgpr0"]
    props = "legalized: true\nregBankSelected: true\n"
    return f"---\nname: {name}\n{props}body: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


def packed_read(name, after):
    varying = name == "pair_varying"
    reg = "$vgpr0" if varying else "$sgpr0"
    bank = "vgpr" if varying else "sgpr"
    lines = [f"liveins: {reg}", f"%0:{bank}(i32) = COPY {reg}",
             "%1:vgpr(i32) = COPY %0(i32)", "%2:vgpr(i16) = G_TRUNC %1(i32)",
             "%3:vgpr(i16) = G_CONSTANT i16 3",
             "%4:vgpr(<2 x i16>) = G_BUILD_VECTOR %3(i16), %2(i16)"]
    # Only the second element can vary across active lanes.
    if after:
        lines += ["%5:sgpr(<2 x i16>) = G_AMDGPU_READANYLANE %4",
                  "%6:vgpr(<2 x i16>) = COPY %5(<2 x i16>)"]
    src = "%6" if after else "%4"
    lines += [f"%7:vgpr(i32) = G_BITCAST {src}(<2 x i16>)"]
    if name == "pair_poison":
        lines += ["%8:vgpr(i16) = G_CONSTANT i16 1",
                  "%9:vgpr(<2 x i16>) = G_BUILD_VECTOR %3(i16), %8(i16)",
                  "%10:vgpr(i32) = G_BITCAST %9(<2 x i16>)",
                  "%11:vgpr(i32) = G_ZEXT %3(i16)",
                  f"%12:vgpr(i32) = G_SHL %7, {'%10' if after else '%11'}(i32)",
                  "%13:vgpr(i16) = G_TRUNC %12(i32)"]
        if after:
            lines += ["%14:vgpr(i32) = G_ANYEXT %13(i16)", "%15:vgpr(i16) = G_TRUNC %14(i32)"]
        lines += [f"%16:vgpr(i32) = G_ANYEXT {'%15' if after else '%13'}(i16)"]
    word = "%16" if name == "pair_poison" else "%7"
    lines += [f"%17:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), {word}(i32)",
              "$sgpr0 = COPY %17(i32)", "SI_RETURN_TO_EPILOG implicit $sgpr0"]
    props = "legalized: true\nregBankSelected: true\n"
    return f"---\nname: {name}\n{props}body: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


def merged_read(name, after):
    lines = ["liveins: $sgpr0", "%0:sgpr(i32) = COPY $sgpr0"]
    if after:
        lines += ["%1:sgpr(i32) = G_IMPLICIT_DEF",
                  "%2:sgpr(i64) = G_MERGE_VALUES %0(i32), %1(i32)"]
    else:
        lines += ["%2:sgpr(i64) = G_ANYEXT %0(i32)"]
    lines += ["%3:sgpr(i32), %4:sgpr(i32) = G_UNMERGE_VALUES %2(i64)"]
    src = "%4" if after and name == "merge_high" else "%3"
    lines += [f"%5:vgpr(i32) = COPY {src}(i32)",
              "%6:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %5(i32)",
              "$sgpr0 = COPY %6(i32)", "SI_RETURN_TO_EPILOG implicit $sgpr0"]
    props = "legalized: true\nregBankSelected: true\n"
    return f"---\nname: {name}\n{props}body: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


def body(name, copy=False, last="%0"):
    if name.startswith("merge_"):
        return merged_read(name, copy)
    if name.startswith("pair_"):
        return packed_read(name, copy)
    if name.endswith("_word"):
        return extended_read(name, copy)
    if name.startswith("any_"):
        return read_any(name, copy)
    lines = ["liveins: $vgpr0, $vgpr1", "%0:vgpr(i32) = COPY $vgpr0",
             "%1:vgpr(i32) = COPY $vgpr1"]
    if name.startswith("packed"):
        lines.extend(["%7:vgpr(<2 x i16>) = G_BITCAST %0(i32)",
                      "%8:vgpr(<2 x i16>) = G_BITCAST %1(i32)"])
        if not copy:
            lines.extend(["%15:vgpr(i32) = G_BITCAST %7(<2 x i16>)",
                          "%16:vgpr(i32) = G_BITCAST %8(<2 x i16>)"])
    if name == "wide_shift":
        # A packed amount still counts as a full i32 for generic G_SHL.
        lines.extend(["%7:vgpr(i16) = G_CONSTANT i16 3",
                      "%8:vgpr(<2 x i16>) = G_BUILD_VECTOR %7(i16), %7(i16)",
                      "%9:vgpr(i32) = G_BITCAST %8(<2 x i16>)",
                      "%15:vgpr(i32) = G_ZEXT %7(i16)",
                      f"%16:vgpr(i32) = G_SHL %0, {'%9' if copy else '%15'}(i32)"])
    if name == "clobbered":
        lines[0] += ", $sgpr0"
    if name == "large":
        for i in range(65):
            src = "%0" if i == 0 else f"%{i + 19}"
            lines.append(f"%{i + 20}:vgpr(i32) = G_ADD {src}, %1")
    for i in range(5):
        src = "%84" if name == "large" and i == 0 else f"%{i % 2}"
        if name.startswith("packed"):
            src = f"%{15 + i % 2}"
        if name == "wide_shift" and i == 4:
            src = "%16"
        if copy and name.startswith("packed"):
            vector = last if i == 4 else f"%{7 + i % 2}"
            lines.append(f"%{10+i}:vgpr(i32) = G_BITCAST {vector}(<2 x i16>)")
            src = f"%{10+i}"
        elif copy:
            lines.append(f"%{10+i}:vgpr(i32) = COPY {last if i == 4 else src}")
            src = f"%{10+i}"
        lines.append(f"%{2+i}:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), {src}(i32)")
        lines.append(f"$sgpr{i} = COPY %{2+i}(i32)")
    lines.append("SI_RETURN_TO_EPILOG " + ", ".join(f"implicit $sgpr{i}" for i in range(5)))
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("wave-copy")
if sys.argv[1] == "prove":
    cases = {"interleaved": "%0", "wrong_last": "%1", "clobbered": "$sgpr0", "broadcast": "%2",
             "large": "%0", "packed": "%7", "packed_wrong": "%8", "wide_shift": "%16",
             "merge_low": None, "merge_high": None,
             "pair_ok": None, "pair_varying": None, "pair_poison": None,
             "low_word": None, "high_word": None, "shared_word": None,
             "any_uniform": None, "any_changed": None, "any_varying": None, "any_unbanked": None}
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    header += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in cases)
    header += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    before, after = Path("wave-before.mir"), Path("wave-after.mir")
    before.write_text(header + "".join(body(name) for name in cases))
    after.write_text(header + "".join(body(name, True, last) for name, last in cases.items()))
    result = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    merged = rows["merge_low"]
    assert merged["status"] == "PROVED" and merged["scope"] == "Function", merged
    binding = json.loads((out / f"binding-{merged['index']}.json").read_bytes())
    assert binding["fixExtensions"] == "paired" and binding["dag"]["inputs"] == [32, 32]
    assert "ChoicesSim.planned" in (out / merged["claim"]).read_text()
    exposed = rows["merge_high"]
    assert exposed["status"] == "REFUTED" and exposed["scope"] == "Function", exposed
    (_, coins), traces = exposed["witness"]
    assert coins[0][1] == 1
    assert traces == [["returns", "SI_RETURN_TO_EPILOG", [0]],
                      ["returns", "SI_RETURN_TO_EPILOG", [1]]]
    low = rows["low_word"]
    assert low["status"] == "PROVED" and low["scope"] == "Function", low
    assert low["direction"] == "new_refines_old" and low["wave"]["selectors"] == [None]
    claim = (out / low["claim"]).read_text()
    assert "ChoicesSim.planned" in claim and "AMDGPU.WaveRead.lift" in claim
    # The target can expose arbitrary high bits. A low-word proof cannot apply.
    high = rows["high_word"]
    assert high["status"] == "REFUTED" and high["scope"] == "Function", high
    (_, coins), traces = high["witness"]
    assert coins[0][3] == 1 << 16 and coins[0][9] == 1 << 16
    assert traces == [["returns", "SI_RETURN_TO_EPILOG", [0]],
                      ["returns", "SI_RETURN_TO_EPILOG", [65537]]]
    assert rows["pair_ok"]["status"] == "PROVED", rows["pair_ok"]
    bad = rows["pair_poison"]
    assert bad["status"] == "REFUTED" and bad["scope"] == "Function", bad
    assert bad["wave"]["witnessEntry"] == "all active, replicated inputs"
    claim = (out / bad["claim"]).read_text()
    assert "¬AMDGPU.WaveRead.Refines" in claim and "WaveRead.onSplat" in claim
    assert "ChoiceProgram.not_refinesOn_of_returns" in claim
    assert bad["witness"][1] == [["returns", "SI_RETURN_TO_EPILOG", [24]],
                                 ["returns", "SI_RETURN_TO_EPILOG", [None]]]
    for name in ("pair_varying", "any_varying", "any_unbanked", "shared_word"):
        row = rows[name]
        assert row["status"] == "UNSUPPORTED", row
        assert row["reason"] == "requires uniform VGPR word before wave read", row
    for name, status in (("any_uniform", "PROVED"), ("any_changed", "REFUTED")):
        row = rows[name]
        assert row["scope"] == "Function" and row["status"] == status, row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
        assert row["wave"]["selectors"] == [None]
        binding = json.loads((out / f"binding-{row['index']}.json").read_bytes())
        assert "G_AMDGPU_READANYLANE" in [mi[3] for mi in binding["programs"][1]["insts"]]
    (a, b), outputs = rows["any_changed"]["witness"]
    assert outputs == [[(a + b) % 2**32, (a - b) % 2**32]]
    good = rows["interleaved"]
    assert good["status"] == "PROVED" and good["theorem"] == "programVerified"
    assert good["wave"]["selectors"] == [None] * 5
    binding = json.loads((out / f"binding-{good['index']}.json").read_bytes())
    assert all(len(p["observations"]) == 5 for p in binding["programs"])
    large = rows["large"]
    assert large["status"] == "PROVED" and large["theorem"] == "programVerified"
    binding = json.loads((out / f"binding-{large['index']}.json").read_bytes())
    assert len(binding["dag"]["nodes"]) == 65
    packed = rows["packed"]
    assert packed["status"] == "PROVED" and packed["theorem"] == "programVerified", packed
    assert packed["wave"]["selectors"] == [None] * 5
    for name in ("wrong_last", "packed_wrong"):
        bad = rows[name]
        assert bad["status"] == "REFUTED" and bad["scope"] == "Function", bad
        (x, y), outputs = bad["witness"]
        assert x != y and outputs == [[x, x], [y, y], [x, x], [y, y], [x, y]]
    shift = rows["wide_shift"]
    assert shift["status"] == "REFUTED" and shift["scope"] == "Function", shift
    (x, y), outputs = shift["witness"]
    assert outputs == [[x, x], [y, y], [x, x], [y, y], [(x << 3) & 0xffffffff, None]]
    for name, reason in (("clobbered", "nonterminal physical write"), ("broadcast", "wave source")):
        assert rows[name]["status"] == "UNSUPPORTED" and rows[name]["reason"] == reason, rows[name]
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"]["proven"] == 7 and result["summary"]["refuted"] == 7
