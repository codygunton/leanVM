module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathBack.Contract
public import ProverAsm.Runtime.X64.CallRule

/-!
# The contracts of the forward path functions

`Components::next`, `Component::eq`, `Path::_starts_with` and `Path::_strip_prefix` read paths that their callers own
and write only their stack and what they return. The one fact they give of a path's text is `PathOrd`, that it has a
byte other than `/` and `.`: `starts_with(p, q)` keeps it from `q` to `p`, which ends the loops over a cgroup's parents.

For the other directories, as an `Eff`: `StartsWithSpec`, `StripPrefixSpec`. Inside this directory, as a `MemEff`: `NextSpec`, for
the `Components` of a Unix path that is read from the front only, and `EqSpec`, for the components `next` returns. No
caller in the setup has others.
-/

namespace ProverAsm.Runtime.Topo.PathFwd

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo.PathBack (PathOrd CompsAt Off MemEff bts)

@[expose] public section

/-! ## For the other directories -/

/-- `Path::_starts_with`. -/
def startsWithLabel : Label := "_RNvMs16_NtCs8ZKwes1zzDd_3std4pathNtB6_4Path12__starts_with"

/-- `Path::_strip_prefix`. -/
def stripPrefixLabel : Label := "_RNvMs16_NtCs8ZKwes1zzDd_3std4pathNtB6_4Path13__strip_prefix"

/-- The entry of a function of two paths, `RSI` bytes at RDI and `RCX` bytes at RDX. -/
def TwoPaths [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  CallOk rt S σ [] m ∧ CallerBytes σ S m (reg m .rdi) (reg m .rsi).toNat ∧
    CallerBytes σ S m (reg m .rdx) (reg m .rcx).toNat

/-- **`p.starts_with(q)`** (`p` in RDI and RSI, `q` in RDX and RCX): AL is `0` or `1`; if it is `1` and `q` has a byte
other than `/` and `.`, so has `p`. -/
def StartsWithSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, TopoOrStop (Kraken.label! startsWithLabel) (TwoPaths rt S σ)
    (fun m m' ↦ Eff rt S σ σ NoG [] [] m m' ∧ (reg m' .rax).toNat % 2 ^ 8 ≤ 1 ∧
      ((reg m' .rax).toNat % 2 ^ 8 = 1 → PathOrd m.dmem (reg m .rdx) (reg m .rcx).toNat →
        PathOrd m.dmem (reg m .rdi) (reg m .rsi).toNat))

/-- **`p.strip_prefix(q)`**, the arguments as for `starts_with`: RAX is `0`, or RAX and RDX are a part of `p`. -/
def StripPrefixSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, TopoOrStop (Kraken.label! stripPrefixLabel) (TwoPaths rt S σ)
    (fun m m' ↦ Eff rt S σ σ NoG [] [] m m' ∧ (reg m' .rax = 0 ∨
      ∃ i j, i ≤ j ∧ j ≤ (reg m .rsi).toNat ∧ reg m' .rax = reg m .rdi + BitVec.ofNat 64 i ∧
        (reg m' .rdx).toNat = j - i))

/-! ## `Components::next` -/

/-- `<Components as Iterator>::next`. -/
def nextLabel : Label :=
  "_RNvXsi_NtCs8ZKwes1zzDd_3std4pathNtB5_10ComponentsNtNtNtNtCskADBYZwJmSU_4core4iter6traits8iterator8Iterator4next"

/-- **The entry of `next(out, c)`** (RDI, RSI): the `Components` of a path of `n` bytes at `p`, `front` at `f` (`1`
before the first component, `2` after), `back` at `2`, the root flag `h`, set at the start only before a `/`. -/
structure NextPre (S : Nat) (p : BitVec 64) (n f h : Nat) (m : MachineData) : Prop where
  stk : StackOk m S
  le : 32 ≤ S
  df : m.df = false
  out : Off S m (reg m .rdi) 24
  self : Off S m (reg m .rsi) 59
  path : Off S m p n
  sep : Apart (reg m .rdi) 24 (reg m .rsi) 59
  sepOut : ∀ i < n, ¬ InRange (reg m .rdi) 24 (p + BitVec.ofNat 64 i)
  sepSelf : ∀ i < n, ¬ InRange (reg m .rsi) 59 (p + BitVec.ofNat 64 i)
  comps : CompsAt m.dmem (reg m .rsi) p n f h
  back : WordAt m.dmem (reg m .rsi + 57#64) 1 2
  front : f = 1 ∨ f = 2
  root : h ≤ 1
  slash : f = 1 → h = 1 → 0 < n ∧ bts m.dmem p 0 = 47

/-- What `next` writes: the first 24 bytes of the result, and the path, the length and `front` of the `Components`. -/
def NextG (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (reg m .rdi) 24 q ∨ InRange (reg m .rsi) 16 q ∨ InRange (reg m .rsi + 56#64) 1 q

/-- **What `next` returns** at `out` for a path of `n` bytes at `p`: none (the tag `255`), and the path had only `/` and
`.`; or a component with a tag `6` to `9`, at least one byte off the path. The tag `9` is a name, a part of what was
taken off. A byte other than `/` and `.` stays in the path or is in the name. -/
def NextRes (d d' : DataMem) (out c p : BitVec 64) (n : Nat) : Prop :=
  (WordAt d' out 1 255 ∧ ¬ PathOrd d p n) ∨
    ∃ t s, 6 ≤ t ∧ t ≤ 9 ∧ WordAt d' out 1 t ∧ 0 < s ∧ s ≤ n ∧ WordAt d' c 8 (p + BitVec.ofNat 64 s).toNat ∧
      WordAt d' (c + 8#64) 8 (n - s) ∧ WordAt d' (c + 56#64) 1 2 ∧
      (t ≠ 9 → PathOrd d p n → PathOrd d (p + BitVec.ofNat 64 s) (n - s)) ∧
      (t = 9 → ∃ o l, o + l ≤ s ∧ WordAt d' (out + 8#64) 8 (p + BitVec.ofNat 64 o).toNat ∧
        WordAt d' (out + 16#64) 8 l ∧
        (PathOrd d p n → PathOrd d (p + BitVec.ofNat 64 o) l ∨ PathOrd d (p + BitVec.ofNat 64 s) (n - s)))

/-- **`<Components as Iterator>::next`.** -/
def NextSpec [Host] (S : Nat) : Prop :=
  ∀ p n f h, TopoOrStop (Kraken.label! nextLabel) (NextPre S p n f h)
    (fun m m' ↦ MemEff S (NextG m) m m' ∧ NextRes m.dmem m'.dmem (reg m .rdi) (reg m .rsi) p n)

/-! ## `Component::eq` -/

/-- `<Component as PartialEq>::eq`. -/
def eqLabel : Label := "_RNvXs1Y_NtCs8ZKwes1zzDd_3std4pathNtB6_9ComponentNtNtCskADBYZwJmSU_4core3cmp9PartialEq2eq"

/-- **A component at `a`**, as `next` returns it: the tag `t`, and `l` bytes at `q` for a name. -/
structure ItemAt (S : Nat) (m : MachineData) (a : BitVec 64) (t : Nat) (q : BitVec 64) (l : Nat) : Prop where
  off : Off S m a 24
  tag : WordAt m.dmem a 1 t
  ge : 6 ≤ t
  le : t ≤ 9
  ptr : t = 9 → WordAt m.dmem (a + 8#64) 8 q.toNat
  len : t = 9 → WordAt m.dmem (a + 16#64) 8 l
  name : t = 9 → Off S m q l

/-- **The entry of `eq(a, b)`** (RDI, RSI), with the GOT slot of `bcmp`. -/
structure EqPre [Kraken.Labels] (S t t' : Nat) (q q' : BitVec 64) (l l' : Nat) (m : MachineData) : Prop where
  stk : StackOk m S
  df : CallRule m
  a : ItemAt S m (reg m .rdi) t q l
  b : ItemAt S m (reg m .rsi) t' q' l'
  slot : Off S m (gotAddr "bcmp") 8
  got : WordAt m.dmem (gotAddr "bcmp") 8 (Kraken.label! "bcmp").toBitVec.toNat

/-- **`eq(a, b)`**: AL is `0`, or the tags are the same, and for names the bytes. -/
def EqSpec [Host] (S : Nat) : Prop :=
  ∀ t t' q q' l l', Spec (Kraken.label! eqLabel) (EqPre S t t' q q' l l')
    (fun m m' ↦ MemEff S NoG m m' ∧ ((reg m' .rax).toNat % 2 ^ 8 = 0 ∨ (t = t' ∧
      (t = 9 → l = l' ∧ ∀ i < l, bts m.dmem q i = bts m.dmem q' i))))

end

end ProverAsm.Runtime.Topo.PathFwd
