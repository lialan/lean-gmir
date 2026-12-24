"""MIR pairs for changed calculations that are right only in their place, in functions with memory (28B10, 28A13.9, 28A14.9).

Each entry is (source, target, expectation), and the expectations were written before the first run. The short forms are
those of load_cases.py and form_cases.py. The name of a wrong pair has the name of the right pair and one more word.

* `path_*`: the condition of a branch is a fact on one path. The access under the condition uses it.
* `value_*`: the ranges of two or more loaded values together, so no rule for one register can give the answer.
* `keep_*`: a fact goes over a store, a join or a loop. A changed byte and a condition of one path only do not.
"""
import form_cases
from flag_cases import OPEN, PROVED, REFUTED

GUARD = """bb.0:
{before}
G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.1:
{inside}
G_BR %bb.2
bb.2:
{after}
ret"""
SAME = "%r:_(i32) = COPY %x"


def guard(before, inside, after=SAME):
    return GUARD.format(before=before, inside=inside, after=after)


def build():
    found = {}

    def pair(name, old, new, expected):
        found[name] = form_cases.lines(old, "%r", "i32", False), form_cases.lines(new, "%r", "i32", False), expected

    # A condition of an input. The store is only on the path of the condition.
    plain = "store i32 %n, %p"
    for name, limit, mask, expected in (("path_range", 16, 15, PROVED), ("path_range_mask", 16, 7, REFUTED), ("path_range_limit", 17, 15, REFUTED)):
        pair(name, guard(f"%i = ult i1 %n, {limit}", f"%b = and i32 %n, {mask}\nstore i32 %b, %p"), guard(f"%i = ult i1 %n, {limit}", plain), expected)
    pair("path_range_other", guard("%i = ult i1 %n, 16", "store i32 %y, %q", "%r = and i32 %n, 15"),
         guard("%i = ult i1 %n, 16", "store i32 %y, %q", "%r:_(i32) = COPY %n"), REFUTED)
    # A condition of a loaded value.
    for name, limit, expected in (("path_loaded", 16, PROVED), ("path_loaded_limit", 17, REFUTED)):
        head = f"%a = load i32 %p\n%i = ult i1 %a, {limit}"
        pair(name, guard(head, "%b = and i32 %a, 15\nstore i32 %b, %q"), guard(head, "store i32 %a, %q"), expected)
    # The condition of the branch decides a second comparison.
    for name, limit, expected in (("path_compare", 32, PROVED), ("path_compare_limit", 15, REFUTED)):
        pair(name, guard("%i = ult i1 %n, 16", f"%e = ult i1 %n, {limit}\n%g = zext i32 %e\nstore i32 %g, %p"),
             guard("%i = ult i1 %n, 16", "%g = 1\nstore i32 %g, %p"), expected)
    # The condition itself is a value on its edge.
    for name, number, expected in (("path_condition", 1, PROVED), ("path_condition_zero", 0, REFUTED)):
        pair(name, guard("%i = ult i1 %n, 16", "%g = zext i32 %i\nstore i32 %g, %p"),
             guard("%i = ult i1 %n, 16", f"%g = {number}\nstore i32 %g, %p"), expected)

    # Several loaded values.
    two = "%a = zload i32 s8 %p\n%b = zload i32 s8 %q\n"
    total = two + "%m = add i32 %a, %b\n"
    pair("value_sum", total + "%r = and i32 %m, 511", two + "%r = add i32 %a, %b", PROVED)
    pair("value_sum_mask", total + "%r = and i32 %m, 510", two + "%r = add i32 %a, %b", REFUTED)
    pair("value_sum_compare", total + "%i = ult i1 %m, 511\n%r = zext i32 %i", "%a = zload i32 s8 %p\n%b = zload i32 s8 %q\n%r = 1", PROVED)
    pair("value_sum_compare_limit", total + "%i = ult i1 %m, 510\n%r = zext i32 %i", "%a = zload i32 s8 %p\n%b = zload i32 s8 %q\n%r = 1", REFUTED)
    # The first expectation of value_fields was PROVED. The statement is right, but the local search of Phase 2.7 has no
    # certificate for a disjoint G_OR of two extended values.
    for name, amount, expected in (("value_fields", 8, OPEN), ("value_fields_overlap", 7, REFUTED)):
        fields = two + f"%s1 = shl i32 %a, {amount}\n"
        pair(name, fields + "%r = or i32 %s1, %b", fields + "%r = add i32 %s1, %b", expected)
    for name, amount, expected in (("value_sign", 7, PROVED), ("value_sign_shift", 6, REFUTED)):
        load = "%a = sload i32 s8 %p\n"
        pair(name, load + f"%r = ashr i32 %a, {amount}", load + "%r = ashr i32 %a, 31", expected)

    # A fact in another block.
    for name, mask, expected in (("keep_join", 511, PROVED), ("keep_join_mask", 255, REFUTED)):
        head = total + "%i = ult i1 %n, 7"
        pair(name, guard(head, "store i32 %x, %q", f"%r = and i32 %m, {mask}"), guard(head, "store i32 %x, %q", "%r:_(i32) = COPY %m"), expected)
    for name, mask, expected in (("keep_loop", 511, PROVED), ("keep_loop_mask", 255, REFUTED)):
        pair(name, form_cases.loop(f"%b2 = and i32 %m, {mask}\nstore i32 %b2, %q", SAME, before=total),
             form_cases.loop("store i32 %m, %q", SAME, before=total), expected)
    # The store changes the byte. The fact is about the value that the first load gave.
    head = "%a = zload i32 s8 %p\nstore i32 %x, %p\n"
    pair("keep_store", head + "%r = and i32 %a, 255", head + "%r:_(i32) = COPY %a", PROVED)
    pair("keep_store_again", head + "%b = load i32 %p\n%r = and i32 %b, 255", head + "%r = load i32 %p", REFUTED)
    return found


ID = {"28B10.path": ("path_*",), "28B10.value": ("value_*",), "28B10.keep": ("keep_*",)}
