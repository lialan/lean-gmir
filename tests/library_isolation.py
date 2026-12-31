"""Keep the library cache of the tests away from the tests that must make a real library check.

The subject of these tests is strict replay, tampering, forgery, damaged evidence or the library audit. They
run without GMIR_TEST_LIBRARY_CACHE and GMIR_TEST_LIBRARY_CACHE_REPLAY, from the first run that makes the
evidence they check. `test_library_cache.Isolation` finds each such test from its source, and makes sure that
it is covered. A test is protected if one of these is true:

- Its name matches PROTECTED.
- Its body, or a function of its module that it calls (also indirectly), matches CONTENT: a strict replay (also
  through `answers` of test_region_replay.py),
  `gmir replay` or `gmir verify`, a rejection, the library audit or a direct `leanchecker` command.
- The `setUpClass` of its class, or the `setUpModule` of its module, matches CONTENT.
- LISTED names it.

The isolation is one of these:

- `real_library_checks()` as the first statement of `setUpModule` covers the module.
- `@real_library_check` on a class covers the class from its `setUpClass` on, and its subclasses.
- `@real_library_check` on a test method covers the method. It is not sufficient if a class of the test has a
  `setUpClass`, because that method can make the evidence before the test starts.
"""
import functools
import os
import re
import unittest
from unittest import mock

# The two variables of integration/library_cache.py. This module imports nothing from integration/.
NAMES = ("GMIR_TEST_LIBRARY_CACHE", "GMIR_TEST_LIBRARY_CACHE_REPLAY")
# Seconds for one `gmir` command of a test. A command can make a real library check, and production gives that check
# up to worker.LIBRARY_LIMIT. A smaller limit here fails on a busy machine. A command that reaches the limit fails.
COMMAND_LIMIT = 2400
# Tests of changed evidence with an ordinary name: {module: names}.
LISTED = {
    "test_cli": [
        "test_binding", "test_expected_rewrite", "test_export_and_kernel", "test_forged_observation", "test_refutation",
        "test_shared_bitwise_proof"],
    "test_pipeline": [
        "test_directions_and_adapters", "test_forward_statement_and_reverse_diagnostics",
        "test_untrusted_capture_cannot_decide"],
    "test_region_chunks": ["test_a_tampered_or_wrong_cache_never_proves"],
    "test_region_compose": [
        "test_replay_rejects_a_forged_function_proof", "test_the_total_conclusion_needs_old_side_termination"],
    "test_region_replay": [
        "test_borrowed_certificate", "test_certificates", "test_checker_change_rejects", "test_cli_names_the_field",
        "test_complete_reseal", "test_contract_and_coverage", "test_every_bound_file", "test_identity",
        "test_instance_bindings", "test_loop_records", "test_progress_commitment", "test_run_index", "test_snapshots"],
    "test_region_report": ["test_forged_index"],
}
PROTECTED = re.compile(r"tamper|forg|strict|replay|audit|damaged|corrupt|wrong_cache")
# Source text (as ast.unparse writes it) of a strict replay, an argument `replay` or `verify` of a command, a
# rejection, the audit or a direct library check. A key such as result['replay'] does not match.
CONTENT = re.compile(r"""\bstrict\(|\bregion_replay\.strict\b|(?<!region_partial\.)\banswers\(|\bAdapter\(|\bcheck_cached\(|\brecheck\w*\(|logic_audit|"""
                     r"""[(,]\s*['"](?:replay|verify)['"]|REPLAY_REJECTED|\bRejected\b|leanchecker""")


def remove():
    for name in NAMES:
        os.environ.pop(name, None)


def real_library_checks():
    """Turn the library cache off for one test module. Call it first in `setUpModule`."""
    patch = mock.patch.dict(os.environ)
    patch.start()
    unittest.addModuleCleanup(patch.stop)
    remove()


def real_library_check(target):
    """Turn the library cache off for one test method or for one test class."""
    if not isinstance(target, type):
        @functools.wraps(target)
        def run(*args, **kwargs):
            with mock.patch.dict(os.environ):
                remove()
                return target(*args, **kwargs)
        return run

    own = target.__dict__.get("setUpClass")

    def setUpClass(cls):
        patch = mock.patch.dict(os.environ)
        patch.start()
        # unittest also runs the class cleanups if setUpClass fails.
        cls.addClassCleanup(patch.stop)
        remove()
        if own is not None:
            own.__get__(None, cls)()
        else:
            super(target, cls).setUpClass()
    target.setUpClass = classmethod(setUpClass)
    return target
