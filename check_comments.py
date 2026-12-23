# Run inside the annotated edition.
from pathlib import Path
from hashlib import sha256
for row in Path('evidence/reading-lean.sha256').read_text().splitlines():
    digest, path = row.split('  ')
    if sha256(Path(path).read_bytes()).hexdigest() != digest:
        raise ValueError('Annotated file differs from the build record: ' + path)
for row in Path('unannotated.sha256').read_text().splitlines():
    digest, path = row.split('  ')
    data = Path(path).read_bytes().splitlines(keepends=True)
    result = b''.join(l for l in data if not l.lstrip().startswith('-- \u2502 '.encode()))
    if sha256(result).hexdigest() != digest:
        raise ValueError(path)
    print(path, 'matches the source after removing annotations')
