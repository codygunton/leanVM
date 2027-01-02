module

public import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Heavy

/-!
# A chain of templates inside a stretch

A piece of arithmetic in one go needs templates with vector registers, whose values the next one takes over as ghosts (`Closure.absCut`). `ChainAt`: the state is at such a template. Its regions are the frame and bytes that the
piece only reads, which may overlap (two constants may be one). `ChainAt.step`: a walk from the template. `ChainAt.next`: its leaf is at the next template. A chain may use RBX, RBP and R13 to R15 as it likes: `ChainAt.path` gives the
stretch back where the last template has RBP and R13 as they were.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **The state is at the template `A`** with the ghosts `g`, in a chain that began in the memory `d0`: only the ranges `L` of the frame have changed since. The regions besides the frame are `rs`, which the chain only reads. -/
structure ChainAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat)
    (own : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (d0 : DataMem) (k : Nat) (rs : List (BitVec 64 × Nat)) (A : Cut2) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + A.i)
  kept : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines own st.data
  frame : FrSame m0 L d0 st.data.dmem
  same : ∀ q, ¬ scratchRet m0 S q → st.data.dmem.get? q = d0.get? q
  regions : A.regions g = frameReg m0 :: rs
  ro : ∀ r, r < rs.length → (r + 1) ∈ A.ro
  seen : ∀ r ∈ rs, Seen S m0 st.data.dmem r
  m : Match (A.envAt k g st.data) A.S st.data

/-- **The check of an edge of a chain**: the leaf `S` at the template `B`, whose regions are those of `A`. It writes the ranges `lim` of the frame, which are in `L`. -/
def chainOk (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) (lim L : List (Nat × Nat)) : Bool :=
  edgeOk2 σ A B B.rs.length S ((0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) && decide (S.reg .rsp = some (.ptr 0 (8 : Nat))) && decide (A.rs = B.rs) && (A.rs.all fun r ↦ (σ.lookup r.1).isNone) &&
    (lim.all fun r ↦ Nat.ble (r.2 + 8) frameSize) && within lim L && (List.range (A.rs.length - 1)).all fun r ↦ B.ro.contains (r + 1)

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {d0 : DataMem} {k : Nat} {rs : List (BitVec 64 × Nat)} {A B : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState} {R : MachineState → Prop}

local notation "Chain'" => ChainAt rt S σ T pool wp tb cell sc blocks W m0 σ' lines own L d0 k rs
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

/-- The environment of a template whose regions besides the frame are only read is well formed. -/
theorem chain_wf (H : Home') (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines own st.data) (hrs : A.regions g = frameReg m0 :: rs) (hro : ∀ r, r < rs.length → (r + 1) ∈ A.ro)
    (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r) : (A.envAt k g st.data).WFRo := by
  have hb : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (A.envAt k g st.data).regions[r]? = some (b, n) → (frameReg m0 :: rs)[r]? = some (b, n) := fun h ↦ by rw [← hrs]; exact h
  have hall : ∀ r ∈ frameReg m0 :: rs, Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := fun r h1 ↦ by
    rcases List.mem_cons.mp h1 with rfl | h1
    · exact ⟨frameReg_map H h, frameReg_wrap H⟩
    · exact ⟨(hr r h1).map, (hr r h1).noWrap⟩
  refine ⟨fun r b n h1 ↦ (hall _ (List.mem_of_getElem? (hb h1))).2, fun r b n h1 ↦ (hall _ (List.mem_of_getElem? (hb h1))).1, fun r r' b b' n n' hnr hne h1 h2 ↦ ?_⟩
  have h1 := hb h1
  have h2 := hb h2
  cases r with
  | succ r =>
    rw [List.getElem?_cons_succ] at h1
    exact absurd (hro r (List.getElem?_eq_some_iff.mp h1).1) hnr
  | zero =>
    cases r' with
    | zero => exact absurd rfl hne
    | succ r' =>
      rw [List.getElem?_cons_succ] at h2
      cases h1
      exact frameReg_apart H (hr _ (List.mem_of_getElem? h2))

/-- **A walk from a template of the chain.** -/
theorem ChainAt.step (H : Home') (h : Chain' A g st) {code : List Directive} (hpl : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st) (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st :=
  walk_step hpl hw h.pc (chain_wf H h.kept h.regions h.ro h.seen) h.m hret hs cont

/-- **A leaf is at the next template.** -/
theorem ChainAt.next (H : Home') (h : Chain' A g st) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hst : lf.stop = .at B.i) {σe : List (Nat × Sym)} {lim : List (Nat × Nat)} (hok : chainOk σe A B lf.S lim L = true)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σe (A.envAt k g st.data)) st'.data) = (B.envAt k (gOf σe (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σe (A.envAt k g st.data)) st'.data)).toNat < q.2) : Chain' B (gOf σe (A.envAt k g st.data)) st' := by
  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hok, hsp⟩, hrs⟩, hlk⟩, hfit⟩, hL⟩, hro⟩ := hok
  simp only [edgeOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hr⟩, hvr⟩, hw⟩, -⟩, -⟩, hlim⟩, -⟩, hlo⟩ := hok
  have hv : GOk σe [] (A.envAt k g st.data) (gOf σe (A.envAt k g st.data)) := fun _ _ ↦ rfl
  have hwf := chain_wf (k := k) H h.kept h.regions h.ro h.seen
  have hm := hl.1
  have hpc := hl.2.2
  rw [hst] at hpc
  have hreg : B.regions (gOf σe (A.envAt k g st.data)) = frameReg m0 :: rs := by
    rw [← h.regions]
    show B.rs.map _ = A.rs.map _
    rw [← hrs]
    refine List.map_congr_left fun r hr' ↦ ?_
    have := List.all_eq_true.mp hlk r hr'
    have e : gOf σe (A.envAt k g st.data) r.1 = g r.1 := by
      simp only [gOf, sv, Option.isNone_iff_eq_none.mp this, Option.getD_none, Sym.eval]
      rfl
    rw [e]
  have hb0 : (A.regions g)[0]? = some (frameReg m0) := by rw [h.regions]; rfl
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 (depth m0) := by
    have h0 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((8 : Nat) : Int) := hm.regs .rsp _ hsp
    have h1 : (A.envAt k g st.data).base 0 = frameBase m0 := by
      show (((A.regions g)[0]?).map (·.1)).getD 0 = _
      rw [hb0]
      rfl
    have h2 := H.rsp
    have h3 := H.base_nat
    have h4 := H.room
    have h5 := H.depth
    rw [h0, h1, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3, H.sub (by omega)]
    omega
  have hz : ∀ p ∈ (0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8), p.1 = 0 ∧ p.2.2 ≤ frameSize := fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨rfl, by decide⟩
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hp
    exact ⟨rfl, Nat.le_of_ble_eq_true (List.all_eq_true.mp hfit r hr')⟩
  obtain ⟨k1, f1, q1⟩ := leaf_keep H h.kept (env := A.envAt k g st.data) rfl rfl hwf hb0 hm hrsp hlim fun p hp ↦ .inl (hz p hp)
  have f1 : FrSame m0 lim st.data.dmem st'.data.dmem := fun i hi hL' ↦ f1 i hi fun r hr' ↦ by
    have e : frOf ((0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) = (0, 0) :: frOf (lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) := rfl
    rw [e, frOf_map] at hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact .inr (Nat.zero_le _)
    · exact hL' r hr'
  have s1 : ∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ q1 q hq fun p hp hne ↦ absurd (hz p hp).1 hne
  refine ⟨hpc, k1, h.frame.into f1 hL, fun q hq ↦ (s1 q hq).trans (h.same q hq), hreg, fun r hr' ↦ ?_, fun r hr' ↦ (h.seen r hr').keep fun q hq ↦ s1 q ((h.seen r hr').stack q hq), ?_⟩
  · have hn : A.rs.length = rs.length + 1 := by
      have := congrArg List.length h.regions
      simpa [Cut.regions] using this
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hro r (List.mem_range.mpr (by omega)))
  · refine Cut2.match_of (fun q hq ↦ regOk_eval hv hm (List.all_eq_true.mp hr q hq)) (fun w hw' i hi ↦ ?_) (labels_inherit hv (fun l r h' ↦ h.m.labels l r h') hlo) hal (fun p hp ↦ vregOk_eval hv hm (List.all_eq_true.mp hvr p hp)) hbd
    obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes hv hm (List.all_eq_true.mp hw w hw')
    rw [hb]
    exact hby i hi

/-- **A stretch enters a chain.** -/
theorem ChainAt.enter {ps : BitVec 64} {t : PsArgs} {L0 : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8}
    (P : Path rt S σ T pool wp tb cell sc blocks W m0 ps t L0 hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Host.addrOf (k + A.i)) (hrs : A.regions g = frameReg m0 :: rs)
    (hro : ∀ r, r < rs.length → (r + 1) ∈ A.ro) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r) (hm : Match (A.envAt k g st.data) A.S st.data) :
    ChainAt rt S σ T pool wp tb cell sc blocks W m0 σ' lines (l1 ++ pv.block 1 ++ l2) L st.data.dmem k rs A g st :=
  ⟨hpc, P.kept, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, hrs, hro, hr, hm⟩

/-- **The stretch goes on after a chain** that leaves RBP and R13 as they were. -/
theorem ChainAt.path (H : Home') {ps : BitVec 64} {t : PsArgs} {L0 : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {m : MachineData}
    (hps : PsIn rw ps t) (P : Path rt S σ T pool wp tb cell sc blocks W m0 ps t L0 hold h0 lines (depth m0) l1 l2 σ' pv sp bytes m)
    (h : ChainAt rt S σ T pool wp tb cell sc blocks W m0 σ' lines (l1 ++ pv.block 1 ++ l2) L m.dmem k rs A g st) {L1 : List (Nat × Nat)} (hf : FrSame m0 L1 m.dmem st.data.dmem) (hL : within L1 L0 = true)
    (hbp : reg st.data .rbp = reg m .rbp) (h13 : reg st.data .r13 = reg m .r13) : Path rt S σ T pool wp tb cell sc blocks W m0 ps t L0 hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data :=
  ⟨h.kept, hbp.trans P.rbp, h13.trans P.r13, P.frame.into hf hL, P.sub, P.own.trans fun _ hb q hq ↦ h.same q (P.kept.own_stk H (P.mem hb) hq), quiet_transcript H hps P.kept P.tr h.same⟩

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.ChainAt.step
#guard_axioms ProverAsm.Bus.X64.Products.Kit.ChainAt.next
#guard_axioms ProverAsm.Bus.X64.Products.Kit.ChainAt.path
