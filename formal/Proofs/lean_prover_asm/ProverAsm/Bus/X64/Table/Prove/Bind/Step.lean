module

public import ProverAsm.Bus.X64.Table.Prove.Bind.State
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A walk of the loop that binds the challenge

- `bind_walk`: a walk whose leaves write the frame, the record of table `i` and its state's block (`TabByte`), in the regions `W` of the template. Each leaf has `Touch`, and the bytes off the ranges `wl` as they were.
- `Held.rec_seen`, `Held.state_seen`: those regions. `waits_none`: a waiting table has no state.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The leaf writes** the ranges `lim` of the frame, a callee's return address, and the ranges `wl` of the regions `W` (region, bytes). RSP is at offset `o` of region `0`, RBP as in the template. -/
def BindLeaf (W : List (Nat × Nat)) (S : SState) (o : Nat) (lim : List (Nat × Nat)) (wl : List (Nat × Nat × Nat)) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 (o : Nat))) && (writesWithin S ((0, 0, 8) :: (lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) ++ wl) && (lim.all (fun r ↦ Nat.ble (r.2 + 8) frameSize) &&
    (wl.all (fun p ↦ W.any fun w ↦ decide (w.1 = p.1) && Nat.ble p.2.2 w.2) && decide (S.reg .rbp = some (.var 18)))))

/-- Table `i`'s bytes and the held blocks have the regions `W` of a template. -/
def RegionsIn (W : List (Nat × Nat)) (P : Ptrs) (i : Nat) (own : List (BitVec 64 × Nat)) (rgs : List (BitVec 64 × Nat)) : Prop :=
  ∀ w ∈ W, w.1 ≠ 0 ∧ ∀ b n, rgs[w.1]? = some (b, n) → w.2 ≤ n ∧ ∀ q, InRange b n q → TabByte P i q ∧ InRegions own q

end

public section

section
variable [Host] {c : TCall} {i : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own rs : List (BitVec 64 × Nat)} {P : Ptrs} {pv : VecHdr} {k : Nat} {A : Cut2} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A walk of the loop.** -/
theorem bind_walk (W : List (Nat × Nat)) (H : HomeC c) (ho : own = P.blocks c.a.n ++ pv.block 1) (h : KeptC c (depth c.m0) σ' lines own st.data) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) (hpl : Placed tableCode k)
    {vs : List (BitVec 64)} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs)
    (hr : AllOf (Seen c.S c.m0 st.data.dmem) rs) (hp : SepRo A.ro 1 rs) (hW : RegionsIn W P i own (A.regions (gh c vs))) (hpc : st.pc = Host.addrOf (k + A.i)) {rg : List (Reg64 × Sym)}
    (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: rg) (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k (gh c vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt k (gh c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k (gh c vs) st.data))) A.words)
    (hlab : AllOf (fun p : Label × Nat ↦ (A.envAt k (gh c vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k (gh c vs) st.data) = (A.envAt k (gh c vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k (gh c vs) st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k (gh c vs) st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gh c vs) st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim wl f', BindLeaf W lf.S o lim wl = true ∧ o + f' = depth c.m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k (gh c vs) st.data) k st1 → Reaches s0 st1 →
      KeptC c f' σ' lines own st1.data → Touch c lim P pv i st.data st1.data →
      (∀ q, ¬ scratchRet c.m0 c.S q → (∀ p ∈ wl, ∀ b n, (A.regions (gh c vs))[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → st1.data.dmem.get? q = st.data.dmem.get? q) →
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
  have hwl : ∀ p ∈ wl, p.1 ≠ 0 ∧ ∀ b n, (A.regions (gh c vs))[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → TabByte P i q ∧ InRegions own q := fun p hp ↦ by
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
  obtain ⟨h1, h2, h3⟩ := tmpl_leaf H h hrs hr' hp hl ok1 hof ok2 (fun p hp ↦ (List.mem_append.mp hp).imp (hfr p) fun hp ↦ ⟨(hwl p hp).1, fun b n hb ↦ ⟨((hwl p hp).2 b n hb).1, fun q hq ↦ .inr (((hwl p hp).2 b n hb).2 q hq).2⟩⟩)
  have same : ∀ q, ¬ scratchRet c.m0 c.S q → (∀ p ∈ wl, ∀ b n, (A.regions (gh c vs))[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq hx ↦ h3 q hq fun p hp hne ↦ (List.mem_append.mp hp).elim (fun hp ↦ absurd (hfr p hp).1 hne) (hx p)
  have off : ∀ q, ¬ TabByte P i q ∨ ¬ InRegions own q → ∀ p ∈ wl, ∀ b n, (A.regions (gh c vs))[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) := fun q hq p hp b n hb hx ↦ by
    obtain ⟨a1, a2⟩ := (hwl p hp).2 b n hb
    have hmem := List.mem_of_getElem? hb
    rw [hrs] at hmem
    have hnw : NoWrap b n := (List.mem_cons.mp hmem).elim (fun e ↦ (Prod.mk.inj e).1 ▸ (Prod.mk.inj e).2 ▸ frameReg_wrap H) fun hm ↦ (hr' _ hm).noWrap
    have := a2 q ((inRange_iff hnw).mpr (by omega))
    exact hq.elim (fun h ↦ h this.1) fun h ↦ h this.2
  refine hc st1 hl hs1 h1 ⟨(tmpl_reg hl ok5).trans hbp.symm, fun j hj hx ↦ h2 j hj fun r hm ↦ ?_, fun b hb q hq hn ↦ same q (h.own_stk H (ho ▸ hb) hq) (off q (.inl hn)),
    fun q hq ↦ same q (fun hx ↦ H.stk_blocks hx (inl_reg hq)) (off q (.inr fun ⟨b, hb, hin⟩ ↦ h.own_rw H hb hin hq))⟩ same
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hp, h0⟩ := List.mem_filter.mp hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact .inr (Nat.zero_le _)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      simpa using hx r hr
  · exact absurd (beq_iff_eq.mp h0) (hwl p hp).1

end

section
variable [Host] {c : TCall} {r i n : Nat} {T : Table} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m : MachineData}

/-- **The record of table `i`** as a region. -/
theorem Held.rec_seen (H : HomeC c) (h : Held c r i n T σ' lines P d rk sp bytes pv m) : Seen c.S c.m0 m.dmem (recOf P i, tableBytes) ∧
    ∀ q, InRange (recOf P i) tableBytes q → TabByte P i q ∧ InRegions (P.blocks c.a.n ++ pv.block 1) q := by
  have hi := h.lt
  have hk := h.keptC H
  have hm := tables_mem (c := c) (P := P) (pv := pv)
  have hw := (own_live hk hm).2.1
  unfold NoWrap at hw
  simp only [tableBytes] at hw
  have e : (recOf P i).toNat = P.tables.toNat + 224 * i := toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
  refine ⟨(own_seen H hk hm).part (o := tableBytes * i) (k := tableBytes) (by simp only [tableBytes]; omega) (by decide), fun q hq ↦ ⟨.inl hq, _, hm, ?_⟩⟩
  rw [inRange_iff (by rw [e]; simp only [tableBytes]; omega), e] at hq
  simp only [tableBytes] at hq
  exact (inRange_iff (by simp only [tableBytes]; omega)).mpr (by simp only [tableBytes]; omega)

/-- **The block of table `i`'s state** as a region. -/
theorem Held.state_seen (he : Entry c) (H : HomeC c) (h : Held c r i n T σ' lines P d rk sp bytes pv m) {v : BitVec 64 × Nat} (hv : (bufOf P i).state = some v) (h0 : 0 < v.2) :
    (v.1, 192 * v.2) ∈ P.blocks c.a.n ++ pv.block 1 ∧ Seen c.S c.m0 m.dmem (v.1, 192 * v.2) ∧
      (∀ q, InRange v.1 (192 * v.2) q → TabByte P i q ∧ InRegions (P.blocks c.a.n ++ pv.block 1) q) ∧ Apart (recOf P i) tableBytes v.1 (192 * v.2) := by
  have hk := h.keptC H
  have hl := (h.table he).2
  have hms := state_mem hv h0
  have hm := bufs_mem (c := c) (pv := pv) (hl.symm ▸ h.lt) hms
  have hne : (P.tables, 6 * tableBytes) ≠ (v.1, 192 * v.2) := fun e ↦ by
    have hn := (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp (own_nodup hk)).1).1).1
    refine hn (e ▸ List.mem_flatMap.mpr ⟨_, ?_, hms⟩)
    rw [bufOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl.symm ▸ h.lt)]
    exact List.getElem_mem _
  obtain ⟨s1, s2⟩ := h.rec_seen H
  refine ⟨hm, own_seen H hk hm, fun q hq ↦ ⟨.inr ⟨v, hv, hq⟩, _, hm, hq⟩, ProverAsm.Runtime.Fragment.apart_of_disjoint (by decide) (by omega) s1.noWrap (own_live hk hm).2.1 fun q hq hq' ↦ ?_⟩
  obtain ⟨b, hb, hx⟩ := (s2 q hq).2
  have hbT : InRange P.tables (6 * tableBytes) q := by
    have hi := h.lt
    have hw := (own_live hk (tables_mem (c := c) (P := P) (pv := pv))).2.1
    unfold NoWrap at hw
    simp only [tableBytes] at hw
    have e : (recOf P i).toNat = P.tables.toNat + 224 * i := toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
    rw [inRange_iff (by rw [e]; simp only [tableBytes]; omega), e] at hq
    simp only [tableBytes] at hq
    exact (inRange_iff (by simp only [tableBytes]; omega)).mpr (by simp only [tableBytes]; omega)
  exact hne (own_eq hk tables_mem hm hbT hq')

end

/-! ## A waiting table has no state -/

/-- Every table of at most `f` variables has none. -/
private theorem none_at {a : TableArgs} : ∀ {r : Nat}, r ≤ a.n → ∀ {sp sp' : Sponge} {d : Driver} {bytes : List UInt8}, transcriptRun (driverAt a r) sp = some (d, sp', bytes) → ∀ t ∈ d.tables, t.tau ≤ a.n - r → t.state = none
  | 0, _, _, _, _, _, h, t, ht, _ => by
    simp only [driverAt, transcriptRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    simp only [driver0, initTables, List.mem_map] at ht
    obtain ⟨_, -, rfl⟩ := ht
    rfl
  | r + 1, hr, sp, sp', d, bytes, h, t, ht, hf => by
    rw [driverAt_succ, transcriptRun_bind] at h
    rcases hd : transcriptRun (drawnAt a r) sp with _ | ⟨⟨d0, rk⟩, sp1, b1⟩
    · rw [hd] at h; cases h
    rw [hd] at h
    simp only [transcriptRun, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, h0⟩ := drawnAt_driver hd
    obtain ⟨rfl, -, -⟩ := h
    have ih := none_at (by omega) h0
    have hm : varAt a r = a.n - (r + 1) := by unfold varAt; omega
    obtain ⟨t1, h1, rfl⟩ := List.mem_map.mp (show t ∈ (roundMsg a.zeta (varAt a r) d0).2.1.map (bindAll a.zeta (varAt a r) rk (shrinkEqHigh d0.eqr)) from ht)
    have ht1 : (bindAll a.zeta (varAt a r) rk (shrinkEqHigh d0.eqr) t1).tau = t1.tau := by
      unfold bindAll Table.bind
      split
      · dsimp only
        split
        · split <;> rfl
        · rfl
      · rfl
    rw [ht1, ← hm] at hf
    unfold roundMsg at h1
    rw [messages_eq] at h1
    obtain ⟨t0, h2, rfl⟩ := List.mem_map.mp h1
    have h3 : (if varAt a r < t0.tau then (t0.message d0.eqr (varAt a r) (a.zeta.getD (varAt a r) 0) 0).2.1 else t0).tau = t0.tau := by
      split
      · unfold Table.message
        split <;> rfl
      · rfl
    rw [h3] at hf
    have hn : ¬ varAt a r < t0.tau := by omega
    simp only [hn, ite_false, bindAll]
    exact ih t0 h2 (by omega)

/-- **A waiting table has no state.** -/
theorem waits_none {c : TCall} {r i : Nat} {d : Driver} {rk : E} {sp sp' : Sponge} {bytes : List UInt8} (hr : r < c.a.n) (h : transcriptRun (drawnAt c.a r) sp = some ((d, rk), sp', bytes)) (h6 : d.tables.length = 6) (hi : i < 6)
    (hw : (tabOf c.a r i d).tau ≤ varAt c.a r) : (tabOf c.a r i d).state = none := by
  obtain ⟨_, _, hdr⟩ := drawnAt_driver h
  have e : tabOf c.a r i d = if varAt c.a r < (d.tables.getD i default).tau then ((d.tables.getD i default).message d.eqr (varAt c.a r) (c.a.zeta.getD (varAt c.a r) 0) 0).2.1 else d.tables.getD i default := by
    unfold tabOf roundMsg
    rw [messages_eq]
    exact list_getD_map _ _ (by omega) _ _
  by_cases hx : varAt c.a r < (d.tables.getD i default).tau
  · exfalso
    rw [e, ite_eq_left hx] at hw
    have : ((d.tables.getD i default).message d.eqr (varAt c.a r) (c.a.zeta.getD (varAt c.a r) 0) 0).2.1.tau = (d.tables.getD i default).tau := by
      unfold Table.message
      split <;> rfl
    omega
  · rw [e, ite_eq_right hx]
    refine none_at hr.le hdr _ ?_ (by unfold varAt at hx; omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _

end

#guard_axioms bind_walk
#guard_axioms Held.state_seen
#guard_axioms waits_none

end ProverAsm.Bus.X64.Table.Prove.Bind
