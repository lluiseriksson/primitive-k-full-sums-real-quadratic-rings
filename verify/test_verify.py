"""Regression and cross-implementation tests."""
from struct import pack
import pytest
import bounds as h
import arithmetic as a
import verify_zero_float as v


@pytest.fixture(scope='session')
def binary(tmp_path_factory):
    return v.build(tmp_path_factory.mktemp('cpp'))


@pytest.mark.parametrize('d',h.FIELDS)
def test_join(binary,d):
    line,classes = v.read(d,10,v.execute(binary,d,10))
    assert line.startswith('join ')
    assert classes==a.small_join(d,10)==set(v.EXPECTED[d])


@pytest.mark.parametrize('d',h.FIELDS)
def test_units(d):
    n,_,u = a.unit_sieve(d)
    assert n=={5:139,8:81,12:58,13:68,17:41}[d]
    assert len(u)==int(d in (5,8))


@pytest.mark.parametrize('d',h.FIELDS)
def test_witnesses(d):
    for t in v.EXPECTED[d]:
        assert a.add(t[0],a.add(*t[1:]))==a.ZERO
        assert all(a.coprime(d,t[i],t[i-1]) for i in range(3))
        assert a.orbit(d,t)==t
        assert a.depth(d,t) in (None,5,7)
        for e in [a.UNITS[d],a.inverse(d,a.UNITS[d]),(-1,0)]:
            w = tuple(a.mul(d,x,e) for x in reversed(t))
            assert a.height2(d,w)==a.height2(d,t) and a.orbit(d,w)==t


@pytest.mark.parametrize('d',h.FIELDS)
def test_caps(d):
    n,C = h.reciprocal(d)
    assert (n,C)=={5:(21,298),8:(42,600),12:(45,695),13:(32,549),17:(53,957)}[d]
    assert h.limits(d,5)[1]>v.BITS>=h.limits(d,6)[1]
    assert all(h.cap(d,j)>h.cap(d,j+1) for j in range(5,100))
    assert n*h.gap(d)<2*h.S*h.cap(d,n)
    assert all((j-1)*h.cap(d,j)<C for j in range(5,n+1))


@pytest.mark.parametrize('d',h.FIELDS)
def test_algebra(d):
    x,y = (3,-5),(-1,7)
    assert a.norm(d,a.mul(d,x,y))==a.norm(d,x)*a.norm(d,y)
    assert a.mul(d,x,a.bar(d,x))==(a.norm(d,x),0)
    assert a.sign(d,x)==-1 and a.sign(d,y)==1
    assert a.sign(d,a.ZERO)==0
    assert a.mul(d,a.UNITS[d],a.inverse(d,a.UNITS[d]))==a.ONE


def test_split_minor():
    assert not a.coprime(5,(-367,-269),(-98,367))
    assert not a.coprime(8,(-736,-44),(-173,81))
    assert a.coprime(13,(-17,2),(-15,-2))
    assert a.coprime(17,(1,1),(2,-1))


def test_endpoints():
    t = v.EXPECTED[13][0]
    assert a.inside(13,t,5) and not a.inside(13,t,4)
    for e in range(5,11):
        assert a.iroot(37**e-1,e)==36
        assert a.iroot(37**e,e)==37


def test_residual():
    assert all(a.residual(x) for x in [1,32,64,3**5*7**6,101**8])
    assert not a.residual(3**4*5**5) and not a.residual(17*19)
    assert a.depth(17,(a.ONE,(8,0)))==3


def test_bad_streams():
    with pytest.raises(ArithmeticError):
        v.validate_anchors(5,1,pack('=qq',2,0)*2)
    with pytest.raises(ArithmeticError):
        v.validate_anchors(8,5,b'')
    with pytest.raises(ArithmeticError):
        v.read(5,10,'join 5 5 10 5 15 0 0 0 0')


def test_directed_arithmetic():
    assert v.audit()==(0,0,0)
    h.constant_check()
    h.arch()
    h.local_check()
    for x in [2,3,5,13,17]:
        lo,hi = h.logq(x)
        assert lo<=hi<h.upper(x) and h.upper(x)-h.F(1,h.S)<lo


@pytest.mark.parametrize('d,pattern',[(5,'IIRII'),(8,'RIIIS'),(12,'RRISI'),
                                      (13,'ISIRS'),(17,'SIISR')])
def test_splitting(d,pattern):
    assert ''.join('IRS'[a.splitting(d,p)+1] for p in (2,3,5,13,17))==pattern


def test_order_counts():
    for k,row in [(5,[1,1,0,1,5]),(6,[1,0,0,0,2]),(7,[1,0,0,0,2]),(8,[1,0,0,0,0])]:
        assert [sum(a.depth(d,t) is None or a.depth(d,t)>=k for t in v.EXPECTED[d])
                for d in h.FIELDS]==row
