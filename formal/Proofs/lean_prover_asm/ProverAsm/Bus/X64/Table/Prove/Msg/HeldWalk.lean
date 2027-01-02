module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Step
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A walk of `table_sumcheck::prove` that writes held blocks
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

open ProverAsm.Bus.X64.Table.Prove.Bind (BindLeaf)

set_option Elab.async false

public section

variable [Host] {c : TCall} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own rs : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A walk whose leaves may write held blocks**: the regions `W` of the template (region, bytes), all of whose bytes are in `V`. At a leaf every byte off the stack that is not in `V` is as before. -/
theorem held_walk (W : List (Nat × Nat)) {V : BitVec 64 → Prop} (hVo : ∀ q, V q → InRegions own q) (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own st.data) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) (hpl : Placed tableCode k)
    {vs : List (BitVec 64)} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs)
    (hr : AllOf (Seen c.S c.m0 st.data.dmem) rs) (hp : SepRo A.ro 1 rs) (hW : ∀ w ∈ W, w.1 ≠ 0 ∧ ∀ b n, (A.regions (gh c vs))[w.1]? = some (b, n) → w.2 ≤ n ∧ ∀ q, InRange b n q → V q) (hpc : st.pc = Host.addrOf (k + A.i)) {rg : List (Reg64 × Sym)}
    (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: rg) (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k (gh c vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt k (gh c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k (gh c vs) st.data))) A.words)
    (hlab : AllOf (fun p : Label × Nat ↦ (A.envAt k (gh c vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k (gh c vs) st.data) = (A.envAt k (gh c vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k (gh c vs) st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k (gh c vs) st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gh c vs) st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim wl f', BindLeaf W lf.S o lim wl = true ∧ o + f' = depth c.m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k (gh c vs) st.data) k st1 → Reaches s0 st1 →
      KeptC c f' σ' lines own st1.data → (∀ bs : List (BitVec 64 × Nat), (∀ b ∈ bs, b ∈ own ∧ ∀ q, InRange b.1 b.2 q → ¬ V q) → Stay c lim bs st.data st1.data) →
      (∀ q, ¬ scratchRet c.m0 c.S q → ¬ V q → st1.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  have hr' : ∀ r ∈ rs, Seen c.S c.m0 st.data.dmem r := fun r hm ↦ mem_of_allOf hr hm
  refine tmpl_walk H h hpl hw hrs hr' hp hpc (fun p hm ↦ ?_) (fun w hm ↦ mem_of_allOf hwords hm) (fun p hm ↦ mem_of_allOf hlab hm) (fun p hm ↦ mem_of_allOf hal hm) hv hb hret hs (allOf_imp (fun lf hc st1 hl hs1 ↦ ?_) lv cont)
  · rw [hA] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (h.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hbp
    · exact mem_of_allOf hregs hm
  obtain ⟨o, lim, wl, f', hok, hof, hc⟩ := hc
  simp only [BindLeaf, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨ok1, ok2, ok3, ok4, ok5⟩ := hok
  have hwl : ∀ p ∈ wl, p.1 ≠ 0 ∧ ∀ b n, (A.regions (gh c vs))[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → V q := fun p hp ↦ by
    obtain ⟨w, hw, hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok4 p hp)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at hx
    obtain ⟨h1, h2⟩ := hW w hw
    rw [hx.1] at h1 h2
    exact ⟨h1, fun b n hb ↦ ⟨hx.2.trans (h2 b n hb).1, (h2 b n hb).2⟩⟩
  have hfr : ∀ p ∈ (0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8), p.1 = 0 ∧ p.2.2 ≤ frameSize := fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨rfl, Nat.le_add_left _ _⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact ⟨rfl, Nat.le_of_ble_eq_true (List.all_eq_true.mp ok3 r hr)⟩
  obtain ⟨h1, h2, h3⟩ := tmpl_leaf H h hrs hr' hp hl ok1 hof ok2 (fun p hp ↦ (List.mem_append.mp hp).imp (hfr p) fun hp ↦ ⟨(hwl p hp).1, fun b n hb ↦ ⟨((hwl p hp).2 b n hb).1, fun q hq ↦ .inr (hVo q (((hwl p hp).2 b n hb).2 q hq))⟩⟩)
  have same : ∀ q, ¬ scratchRet c.m0 c.S q → (∀ p ∈ wl, ∀ b n, (A.regions (gh c vs))[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq hx ↦ h3 q hq fun p hp hne ↦ (List.mem_append.mp hp).elim (fun hp ↦ absurd (hfr p hp).1 hne) (hx p)
  have same' : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ V q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ same q h1 fun p hp b n hb hx ↦ by
    obtain ⟨a1, a2⟩ := (hwl p hp).2 b n hb
    have hmem := List.mem_of_getElem? hb
    rw [hrs] at hmem
    have hnw : NoWrap b n := (List.mem_cons.mp hmem).elim (fun e ↦ (Prod.mk.inj e).1 ▸ (Prod.mk.inj e).2 ▸ frameReg_wrap H) fun hm ↦ (hr' _ hm).noWrap
    exact h2 (a2 q ((inRange_iff hnw).mpr (by omega)))
  refine hc st1 hl hs1 h1 (fun bs hbs ↦ ⟨(tmpl_reg hl ok5).trans hbp.symm, fun j hj hx ↦ h2 j hj fun r hm ↦ ?_, fun b hb q hq ↦ same' q (h.own_stk H (hbs b hb).1 hq) ((hbs b hb).2 q hq),
    fun q hq ↦ same' q (fun hx ↦ H.stk_blocks hx (inl_reg hq)) fun hx ↦ let ⟨_, hb, hin⟩ := hVo q hx; h.own_rw H hb hin hq⟩) same'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hp, h0⟩ := List.mem_filter.mp hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact .inr (Nat.zero_le _)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      simpa using hx r hr
  · exact absurd (beq_iff_eq.mp h0) (hwl p hp).1

end

#guard_axioms held_walk

end ProverAsm.Bus.X64.Table.Prove
