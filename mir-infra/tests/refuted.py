"""Check the form of a counterexample, not its value.

A claim can have more than one counterexample, and each one that the kernel accepts is correct. So a suite compares a
witness with a fixed value only if no other value is possible. The product proves that the witness is a counterexample:
the kernel checks it before the report, and the replay phase of the suite checks it again."""


def check_inputs(inputs, widths):
    """Each input has a value of its width. A register input is [width, [register, value]]."""
    assert len(inputs) == len(widths), inputs
    for item, width in zip(inputs, widths):
        if isinstance(item, list):
            assert item[0] == width, inputs
            item = item[1][1]
        # A wide integer is a string.
        assert item is not None and 0 <= int(item) < 1 << width, inputs


def counterexample(row, widths, outputs, sides=False):
    """Check one refuted row. Return the pair (old, new) of each output, where None is poison.

    With sides, the witness has the list of the outputs of each side, and not one pair for each output."""
    assert row["status"] == "REFUTED", row
    inputs, observed = row["witness"]
    if inputs and isinstance(inputs[0], list) and (not inputs[0] or isinstance(inputs[0][0], list)):
        # The registers and the choices of the new side.
        inputs, choices = inputs
        assert isinstance(choices, list), row
    check_inputs(inputs, widths)
    if observed[0][0] == "returns":
        assert observed[1][0] == "returns" and observed[0][1] == observed[1][1], row
        observed, sides = [end[2] for end in observed], True
    pairs = list(zip(*observed, strict=True)) if sides else [tuple(pair) for pair in observed]
    assert len(pairs) == outputs and any(old is not None and old != new for old, new in pairs), row
    return pairs


def changed_bytes(probes):
    """The (space, old, new) of each byte of the final memory that is different on the two sides."""
    return [(space, old, new) for (space, _), (old, new) in probes if old is not None and old != new]
