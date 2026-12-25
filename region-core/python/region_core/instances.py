"""Instance records: the link from one certificate to one place in the code."""
from . import profiles, schema, statement
from .canon import digest
from .evidence import region_hash

UNBOUND = ("instanceKey", "certificateSha256", "trust")


def instance_key(record):
    """The certificate digest and the trust note do not change the instance."""
    return digest({k: v for k, v in record.items() if k not in UNBOUND})


def record(region, dag, contract, *, checker_deps, search_deps, raw, rewrite, status, certificate, certificate_sha,
           failure=None):
    row = dict(
        statementKey=statement.statement_key(dag, contract["direction"], contract["conclusion"], checker_deps),
        semanticExtensions=profiles.local_extensions(region),
        contractHash=region["contractHash"], graphs=region["control"]["graphs"], regionId=region["id"],
        regionHash=region_hash(region), dag=dag, inputs=region["entry"]["inputs"],
        outputs=region["exits"][0]["outputs"], frame=region["frame"],
        coveredIds=dict(old=region["source"]["coveredIds"], new=region["target"]["coveredIds"]), raw=raw,
        certificateSha256=certificate_sha, certificate=certificate, rewrite=rewrite, status=status, failure=failure,
        searchDeps=search_deps, trust=dict(binding="python-checked"))
    row["instanceKey"] = instance_key(row)
    return row


def document(records):
    return schema.stamp("InstanceRecords/v1", instances=records)
