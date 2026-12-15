"""Build one checkable module from pinned author files, keeping upstream untouched."""
from pathlib import Path as P
import hashlib,re,sys
root=P(sys.argv[1])
mods=['QuasiModularForms/'+s for s in 'Ramanujan Serre KanekoZagier Coefficients Intertwine PolynomialModel'.split()]+['UncertaintyPrinciple/G','StrictG']
src=[]
imports=['import Three']
for mod in mods:
    path=(root/(mod+'.lean')) if mod!='StrictG' else P('StrictG.lean')
    text=path.read_text()
    print(mod,hashlib.sha256(path.read_bytes()).hexdigest())
    for imp in re.findall(r'^import (\S+)',text,re.M):
        if imp.replace('.','/') not in mods and 'import '+imp not in imports:imports.append('import '+imp)
    text=re.sub(r'^import .*$', '', text,flags=re.M)
    if mod.endswith('Ramanujan'):
        for d,l in zip('₂₄₆','246'):
            text,c=re.subn('^axiom (ramanujan_E'+d+' .*)$',r'theorem \1 := VerifiedRamanujan.E'+l,text,flags=re.M)
            assert c==1
    assert not re.search(r'^\s*(axiom|sorry|admit)\b',text,re.M)
    src.append('-- '+mod+'\nsection\n'+text+'\nend\n')
print(imports)
P('build/Integrated.lean').write_text('\n'.join(imports)+'\nset_option maxHeartbeats 3000000\n'+'\n'.join(src))
