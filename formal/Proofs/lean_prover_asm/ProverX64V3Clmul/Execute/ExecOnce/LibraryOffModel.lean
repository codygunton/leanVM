module

public import ProverAsm.Runtime.LibcWitness.Pinned.Getenv
public import ProverAsm.Runtime.LibcWitness.Pinned.Host
public import ProverX64V3Clmul.Execute.ExecOnce.LibraryOff
import ProverAsm.Heavy

/-!
# `LibraryOff` is not empty: the model library has it (x86-64)

`libraryOff_model`: on each host that places the witness's C library, `memcpy`, `memset`, `getenv`, the pinned `Once::call` and the stand-ins for `drain` and the two setups,
`LibraryOff fs ls` holds, if no instruction of these bodies is one of a function of `fs` or at an entry of `ls`. The contracts of the real host hold there too, from the same placed code (`runtime_pinned`). The model library has code at `abort`, so this says nothing for a list with `abort`, and so not for all stop entries. As for `runtime_pinned`, the stand-ins are not the pinned functions: this shows that the premise can hold,
and it is no fact on a real C library.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness

/-- The model library does not step in the functions `fs`, nor from an entry of `ls`, if its bodies are not there. -/
public theorem libraryOff_model [H : Host] {B S Sw off k kc ks ko kt kq kg : Nat} {fs : List (Nat × List Directive)} {ls : List Kraken.Label} {lt lo lp : Option String}
    (hp : Placed (libcOf { topology := lt, once := lo, pool := lp }) k) (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true)
    (hc : Placed Common.Memcpy.code kc) (hs : Placed Common.Memset.code ks) (ho : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (ht : Placed (stopAt topologyInitLabel) kt) (hq : Placed (stopAt poolInitLabel) kq) (hg : Placed getenvCode kg) (hf : RuntimeFits (wrt B) S)
    (n1 : ∀ i < (libcOf { topology := lt, once := lo, pool := lp }).length, 0 < Host.layout.size (k + i) → ¬ AtBad (Closed fs ls) (k + i))
    (n2 : ∀ i < (Common.Memcpy.code).length, 0 < Host.layout.size (kc + i) → ¬ AtBad (Closed fs ls) (kc + i))
    (n3 : ∀ i < (Common.Memset.code).length, 0 < Host.layout.size (ks + i) → ¬ AtBad (Closed fs ls) (ks + i))
    (n4 : ∀ i < (ProverX64V3Clmul.Isa.OnceCall.code).length, 0 < Host.layout.size (ko + i) → ¬ AtBad (Closed fs ls) (ko + i))
    (n5 : ∀ i < (stopAt topologyInitLabel).length, 0 < Host.layout.size (kt + i) → ¬ AtBad (Closed fs ls) (kt + i))
    (n6 : ∀ i < (stopAt poolInitLabel).length, 0 < Host.layout.size (kq + i) → ¬ AtBad (Closed fs ls) (kq + i))
    (n7 : ∀ i < (getenvCode).length, 0 < Host.layout.size (kg + i) → ¬ AtBad (Closed fs ls) (kg + i)) :
    LibraryOff fs ls (wrt B) S Sw (BitVec.ofNat 64 tlsBase) off where
  contracts := by
    have h := @runtime_pinned lt lo lp (H.mask (AtBad (Closed fs ls))) k kc ks ko kt B (hp.mask n1) hno (hc.mask n2) (hs.mask n3) (ho.mask n4) (ht.mask n5) kq (hq.mask n6) S
      (by rw [mask_inst]; exact hf) Sw off
    rw [mask_inst] at h
    exact h
  profile := @getenv_anyHost (H.mask (AtBad (Closed fs ls))) kg (hg.mask n7) _ _

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.libraryOff_model
