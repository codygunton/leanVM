module

public import ProverAsm.Whir.Open.Copy
public import ProverAsm.Whir.Open.Free
public import ProverAsm.Contract.Whir.OpenTerms
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# A walk from any template of the opening's body

`any_walk`: a walk from a template whose regions are any places, each data memory and no two with a common byte. `any_leaf`: at a leaf that writes only the body's own memory (`Mine`) the cut is kept, and memory is
the same but where the walk wrote.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.Whir (proverStateBytes)

public section

/-- **The places of a template's regions**: data memory that does not wrap, no two with a common byte. -/
structure Places (d : DataMem) (rs : List (BitVec 64 × Nat)) : Prop where
  ok : ∀ r ∈ rs, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2
  apart : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' : Nat} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState}

theorem Places.wf (h : Places st.data.dmem (A.regions g)) : (A.envAt k g st.data).WFRo := wf_of h.ok h.apart

/-- **A walk from a template.** -/
theorem any_walk {code : List Directive} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hP : Places st.data.dmem (A.regions g)) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  walk_step hp hw hpc hP.wf (Cut2.match_of hregs (fun w hw i hi ↦ by
    obtain ⟨h1, h2⟩ := hwords w hw
    have := known_word h2 (i := i) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this) hlab hal hv hb) hret hs cont

/-- **The cut at a leaf** that writes the ranges `lim`, all of the body's own memory. -/
theorem any_leaf (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own st.data) (hS : 48 ≤ S) (hP : Places st.data.dmem (A.regions g))
    {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f') {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hm : ∀ q, InLim (A.envAt k g st.data) lim q → Mine S ps own m0 q) :
    CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ' lines' own st'.data ∧ SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) := by
  have hs := hl.1.sameOutside_within hP.wf hw
  exact ⟨h.walk H hS hsp hl.1.df (hl.1.kept_ro hP.wf) hs hm, hs⟩

/-- A register at a leaf, with its value. -/
theorem any_reg {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (r : Reg64) (v : Sym) {x : BitVec 64} (h : lf.S.reg r = some v) (hx : v.eval (A.envAt k g st.data) = x) : reg st'.data r = x :=
  (hl.1.regs r v h).trans hx

end

end ProverAsm.Whir.Open.Target
