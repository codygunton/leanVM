module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Desc
public import ProverAsm.Bus.X64.Table.Prove.DispStep
public import ProverAsm.Bus.X64.Table.Prove.Disp.Sites
import ProverAsm.Bus.X64.Table.Jobs.EvalsClaims
import ProverAsm.Bus.X64.Table.Jobs.Share
import ProverAsm.Bus.X64.Table.Prove.Evals.Serial
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The fold of a large table: where the job's bytes lie

- `fold_kind`: each object that the claims read is a part of the frame that the site does not write, a part of a held block, or read-only data of the call.
- `fold_byte`: a byte of the job is one that a claim may use. `fold_places`: the objects, the slots and the claims' vectors are apart as the job's contract asks.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Runtime.X64.DispSite ProverAsm.Bus.X64.Table.Prove.Disp
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The objects in the frame: their places and sizes. -/
def frameObjs : List (Nat × Nat) := [(688, 16), (640, 24), (1080, 8), (1472, 16), (1152, 96), (1488, 48), (1808, 8), (1792, 8), (704, 192), (1016, 1)]

end

public section

section
variable [Host] {c : TCall} {k r i Sd : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {s : MachineData}

omit [Host] in
theorem frameObjs_ok : ∀ p ∈ frameObjs, 0 < p.2 ∧ p.1 + p.2 ≤ 3840 ∧ ∀ x ∈ foldSite.frW, p.1 + p.2 ≤ x.1 ∨ x.1 + x.2 ≤ p.1 := by decide +kernel

variable (he : Entry c) (H : HomeC c) (h : Slotted c r i X v q σ' lines P d rk sp bytes pv s)
include he H h

/-- The state's block and the weights' are held, and are two. -/
theorem fold_held : (v.1, 192 * v.2) ∈ P.blocks c.a.n ++ pv.block 1 ∧ (P.eqr.1, 24 * P.eqr.2) ∈ P.blocks c.a.n ++ pv.block 1 ∧ (v.1, 192 * v.2) ≠ (P.eqr.1, 24 * P.eqr.2) := by
  have J := h.at_
  obtain ⟨-, z2, z3, -, z5, -⟩ := J.sizes he H
  obtain ⟨-, l2⟩ := J.eqr_len he H
  have hq0 : 0 < quarterOf c r i d := Nat.mul_pos z2 z3
  have hb := state_mem J.buf (by omega)
  have hl := (J.held.table he).2.symm ▸ J.held.lt
  have ht : (v.1, 192 * v.2) ∈ P.tabs := by
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, ?_, hb⟩)
    rw [bufOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact List.getElem_mem _
  have hf : (P.eqr.1, 24 * P.eqr.2) ∈ [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)].filter fun r ↦ 0 < r.2 := List.mem_filter.mpr ⟨.head _, by simp only [decide_eq_true_eq]; omega⟩
  exact ⟨bufs_mem hl hb, List.mem_append_left _ (List.mem_append_right _ hf), fun e ↦ (List.nodup_append.mp (List.nodup_append.mp (own_nodup (J.held.keptC H))).1).2.2 _ ht _ hf e⟩

/-- **Each object that the claims read**: in the frame, in a held block, or read-only data. -/
theorem fold_kind {ob : BitVec 64 × Nat} (hr : ob ∈ (jobF c r i X v q P d rk).objs) : (∃ p ∈ frameObjs, ob = (gf c.m0 p.1, p.2)) ∨ (ob.1 = P.eqr.1 ∧ ob.2 ≤ 24 * P.eqr.2) ∨
    ob = (off v.1 (192 * (2 * quarterOf c r i d)), 192 * (2 * quarterOf c r i d)) ∨ ob ∈ inputs c ++ consts := by
  have fr : ∀ p ∈ frameObjs, ob = (gf c.m0 p.1, p.2) → ∃ p ∈ frameObjs, ob = (gf c.m0 p.1, p.2) := fun p h1 h2 ↦ ⟨p, h1, h2⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [FoldJob.chain, Chain.regions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl ⟨(688, 16), by decide, rfl⟩
      · exact .inl ⟨(640, 24), by decide, rfl⟩
      · exact .inl ⟨(1080, 8), by decide, Prod.ext (gf_add c.m0 1064 16).symm rfl⟩
      · exact .inl ⟨(1472, 16), by decide, rfl⟩
      · exact .inl ⟨(1152, 96), by decide, rfl⟩
      · exact .inl ⟨(1488, 48), by decide, rfl⟩
      · exact .inl ⟨(1808, 8), by decide, rfl⟩
      · exact .inl ⟨(1792, 8), by decide, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact .inl ⟨(704, 192), by decide, rfl⟩
      · obtain ⟨l1, l2⟩ := h.at_.eqr_len he H
        exact .inr (.inl ⟨rfl, Nat.mul_le_mul_left _ (by show (shrinkEqHigh d.eqr).toList.length ≤ _; omega)⟩)
      · exact .inl ⟨(1016, 1), by decide, rfl⟩
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))))))))
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain rfl := List.mem_singleton.mp ht
    exact .inr (.inr (.inr (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, foldTable_mem, rfl⟩)))))))

/-- A part of the state's buffer. -/
theorem state_part {a n : Nat} {x : BitVec 64} (ha : a + n ≤ 4 * quarterOf c r i d) (hx : InRange (off v.1 (192 * a)) (192 * n) x) : InRange v.1 (192 * v.2) x ∧ v.1.toNat + 192 * a ≤ x.toNat ∧ x.toNat < v.1.toNat + 192 * (a + n) := by
  obtain ⟨-, -, -, -, z5, z6⟩ := h.at_.sizes he H
  have e : (off v.1 (192 * a)).toNat = v.1.toNat + 192 * a := by
    by_cases hn : 192 * a < 2 ^ 64 - v.1.toNat
    · exact toNat_add_ofNat _ _ (by omega)
    · have h0 : n = 0 := by omega
      subst h0
      exact absurd hx (Nat.not_lt_zero _)
  rw [inRange_iff (by rw [e]; omega), e] at hx
  exact ⟨(inRange_iff (by omega)).mpr (by omega), by omega, by omega⟩

end

section
variable [Host] {c : TCall} {k r i Sd : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {s : MachineData}
variable (he : Entry c) (H : HomeC c) (h : Armed c r i X v q σ' lines P d rk sp bytes pv s)
include he H h

/-- **A byte of the job** is one that a claim may use, and none of a GOT slot. -/
theorem fold_byte (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) {x : BitVec 64} (hx : FoldBytes (jobF c r i X v q P d rk) x) :
    JobByte foldSite σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) s)) (gf c.m0 0) Sd lines σ' s x ∧ GotApart x 1 := by
  have S := h.st.st
  have hk := S.kept
  have ts := taskStep_clr h.some
  have hd := H.depth
  have hr0 := H.rsp
  have eB : LocalArea.bytes = 3840 := rfl
  have hg : (gf c.m0 0).toNat = (rspOf c.m0).toNat - depth c.m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  obtain ⟨b1, b2, -⟩ := fold_held he H S
  have fst : ∀ q, FrW foldSite (gf c.m0 0) q → scratchRet c.m0 c.S q := fun q ⟨x, hx, hin⟩ ↦ by
    have h2 : x.1 + x.2 ≤ 3840 := (by decide : ∀ x ∈ foldSite.frW, x.1 + x.2 ≤ 3840) x hx
    have e : (gf c.m0 0 + BitVec.ofNat 64 x.1).toNat = (gf c.m0 0).toNat + x.1 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hin
    exact H.stkR.mpr (by omega)
  have gp : ∀ {a x : BitVec 64} {n : Nat}, GotApart a n → InRange a n x → GotApart x 1 := fun h hq l hl j hj hx ↦ h l hl j hj (by rw [task_byte hx]; exact hq)
  have ownb : ∀ {b : BitVec 64 × Nat}, b ∈ slotsOf c q :: (P.blocks c.a.n ++ pv.block 1) → InRange b.1 b.2 x →
      JobByte foldSite σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) s)) (gf c.m0 0) Sd lines σ' s x ∧ GotApart x 1 := fun {b} hb hx ↦ by
    have hns := hk.own_stk H hb hx
    exact ⟨hk.mine_byte H hS ts (.inr (.inr ⟨b, hb, hx⟩)) (fun hy ↦ hns (H.stkR.mpr (by omega))) fun hy ↦ hns (fst x hy), gp (Evals.rd_own H hk h.some hb (Nat.le_refl _)).got hx⟩
  have stp := fun {a n : Nat} (ha : a + n ≤ 4 * quarterOf c r i d) (hx : InRange (off v.1 (192 * a)) (192 * n) x) ↦ (state_part he H S ha hx).1
  rcases hx with ⟨ob, hr, hx⟩ | hx | hx
  · rcases fold_kind he H S hr with ⟨p, hp, rfl⟩ | ⟨e1, e2⟩ | rfl | hr
    · obtain ⟨-, p2, p3⟩ := frameObjs_ok p hp
      have hv := H.gf_nat (o := p.1) (by omega)
      rw [inRange_iff (by simp only; omega)] at hx
      simp only at hx
      have hst : scratchRet c.m0 c.S x := H.stkR.mpr (by omega)
      refine ⟨hk.mine_byte H hS ts (.inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩) (by omega) fun ⟨y, hy, hin⟩ ↦ ?_, fun l hl j hj hx ↦ H.rt.2.2.2.2.2 l hl j hj (by rw [task_byte hx]; exact hst)⟩
      have h2 : y.1 + y.2 ≤ 3840 := (by decide : ∀ x ∈ foldSite.frW, x.1 + x.2 ≤ 3840) y hy
      have e : (gf c.m0 0 + BitVec.ofNat 64 y.1).toNat = (gf c.m0 0).toNat + y.1 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e]; omega), e] at hin
      have := p3 y hy
      omega
    · exact ownb (.tail _ b2) (by rw [e1] at hx; exact Nat.lt_of_lt_of_le hx e2)
    · exact ownb (.tail _ b1) (stp (a := 2 * quarterOf c r i d) (n := 2 * quarterOf c r i d) (by omega) hx)
    · have hm : ∀ t ∈ [ob], t ∈ inputs c ++ consts := fun t ht ↦ List.mem_singleton.mp ht ▸ hr
      have hg' : GotApart ob.1 ob.2 := (he.regions.entry (inputs_sub hr)).2.2
      exact ⟨RoAt.job_byte H hk (he.ro.sub hm) (he.off_shared fun t ht ↦ inputs_sub (hm t ht)) (fun t ht ↦ List.mem_singleton.mp ht ▸ hg') hS (by decide) ts ⟨ob, .head _, hx⟩, gp hg' hx⟩
  · refine ownb (.tail _ b1) (stp (a := 0) (n := 4 * quarterOf c r i d) (by omega) ?_)
    rw [Nat.mul_zero, show off v.1 0 = v.1 from BitVec.add_zero _]
    exact hx
  · exact ownb (.head _) hx

/-- No byte of the job is the flag `IN_TASK`. -/
theorem fold_task {x : BitVec 64} (hx : FoldBytes (jobF c r i X v q P d rk) x) : x ≠ itOf c := by
  have S := h.st.st
  have hk := S.kept
  rintro rfl
  obtain ⟨b1, b2, -⟩ := fold_held he H S
  have stp := fun {a n : Nat} (ha : a + n ≤ 4 * quarterOf c r i d) (hx : InRange (off v.1 (192 * a)) (192 * n) (itOf c)) ↦ hk.own_task H (.tail _ b1) (state_part he H S ha hx).1
  rcases hx with ⟨ob, hr, hx⟩ | hx | hx
  · rcases fold_kind he H S hr with ⟨p, hp, rfl⟩ | ⟨e1, e2⟩ | rfl | hr
    · obtain ⟨-, p2, -⟩ := frameObjs_ok p hp
      have ht : (itOf c - gf c.m0 p.1).toNat < p.2 := hx
      have e : gf c.m0 (p.1 + (itOf c - gf c.m0 p.1).toNat) = itOf c := (gf_add ..).trans eq_add_off
      exact H.taskOff.1 (show scratchRet c.m0 c.S (itOf c) from e ▸ H.slot_stk (by show _ < 3840 + 48; omega))
    · exact hk.own_task H (.tail _ b2) (by rw [e1] at hx; exact Nat.lt_of_lt_of_le hx e2)
    · exact stp (a := 2 * quarterOf c r i d) (n := 2 * quarterOf c r i d) (by omega) hx
    · exact (he.ro.free _ ⟨ob, hr, hx⟩).2.2.2 rfl
  · refine stp (a := 0) (n := 4 * quarterOf c r i d) (by omega) ?_
    rw [Nat.mul_zero, show off v.1 0 = v.1 from BitVec.add_zero _]
    exact hx
  · exact hk.own_task H (.head _) hx

/-- **Where the job's bytes lie.** -/
theorem fold_places (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) :
    ProverAsm.Bus.X64.Table.Places c.T (tasksN c r) (FoldBytes (jobF c r i X v q P d rk)) (jobF c r i X v q P d rk).objs (jobF c r i X v q P d rk).slotV (jobF c r i X v q P d rk).own := by
  have S := h.st.st
  have hk := S.kept
  have hd := H.depth
  have hr0 := H.rsp
  have eB : LocalArea.bytes = 3840 := rfl
  obtain ⟨b1, b2, b3⟩ := fold_held he H S
  have got : ∀ {x}, FoldBytes (jobF c r i X v q P d rk) x → ¬ HeapGot x := fun hx ⟨l, hl, _, hy⟩ ↦ (fold_byte he H h hS hx).2 l hl _ hy (by rw [eq_add_off]; exact inRange_self Nat.one_pos)
  -- A byte of the objects that is in a held block.
  have objs : ∀ {b : BitVec 64 × Nat} {x : BitVec 64}, b ∈ slotsOf c q :: (P.blocks c.a.n ++ pv.block 1) → InRange b.1 b.2 x → InRegions (jobF c r i X v q P d rk).objs x →
      b = (P.eqr.1, 24 * P.eqr.2) ∨ InRange (off v.1 (192 * (2 * quarterOf c r i d))) (192 * (2 * quarterOf c r i d)) x := fun {b x} hb hx ⟨ob, hr, hy⟩ ↦ by
    rcases fold_kind he H S hr with ⟨p, hp, rfl⟩ | ⟨e1, e2⟩ | rfl | hr
    · obtain ⟨-, p2, -⟩ := frameObjs_ok p hp
      have hv := H.gf_nat (o := p.1) (by omega)
      rw [inRange_iff (by simp only; omega)] at hy
      simp only at hy
      exact absurd (H.stkR.mpr (by omega)) (hk.own_stk H hb hx)
    · exact .inl (own_eq hk hb (.tail _ b2) hx (by rw [e1] at hy; exact Nat.lt_of_lt_of_le hy e2))
    · exact .inr hy
    · exact (not_both_of_apart (he.ro_own H hk hr (Nat.lt_of_le_of_lt (Nat.zero_le _) hy) hb) (he.ro.off ob hr).1 (own_live hk hb).2.1 hy hx).elim
  have hsl : ∀ w < c.T, ∀ x, (jobF c r i X v q P d rk).slotV w x → InRange (slotsOf c q).1 (slotsOf c q).2 x := fun w hw x hx ↦ by
    have hw1 := (own_live hk (.head _)).2.1
    unfold NoWrap at hw1
    exact inRange_sub (o := 896 * w) (by simp only [slotBytes]; omega) (by simp only at hw1 ⊢; omega) hx
  have slot_ne : ∀ {b : BitVec 64 × Nat}, b ∈ P.blocks c.a.n ++ pv.block 1 → slotsOf c q ≠ b := fun hb e ↦ (List.nodup_cons.mp (own_nodup hk)).1 (e ▸ hb)
  refine ⟨fun ob hr ↦ ?_, fun _ h ↦ .inl h, fun w hw x hx ↦ ?_, fun cl hc x ⟨t, ht, u, hu, hx⟩ ↦ ?_⟩
  · rcases fold_kind he H S hr with ⟨p, hp, rfl⟩ | ⟨e1, e2⟩ | rfl | hr
    · obtain ⟨-, p2, -⟩ := frameObjs_ok p hp
      have hv := H.gf_nat (o := p.1) (by omega)
      unfold NoWrap
      simp only
      omega
    · have := (own_live hk (.tail _ b2)).2.1
      unfold NoWrap at this ⊢
      simp only at this
      rw [e1]
      omega
    · obtain ⟨-, -, -, -, z5, z6⟩ := S.at_.sizes he H
      unfold NoWrap
      have : (off v.1 (192 * (2 * quarterOf c r i d))).toNat ≤ v.1.toNat + 192 * (2 * quarterOf c r i d) := by rw [off, BitVec.toNat_add, BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans (by omega)
      simp only
      omega
    · exact (he.ro.off ob hr).1
  · have hs := hsl w hw x hx
    refine ⟨.inr (.inr hs), got (.inr (.inr hs)), fun hy ↦ ?_⟩
    rcases objs (.head _) hs hy with e | hy
    · exact slot_ne b2 e
    · exact slot_ne b1 (own_eq hk (.head _) (.tail _ b1) hs (state_part he H S (by omega) hy).1)
  · have hu2 : u < 2 * quarterOf c r i d := pairVecs_lt hu
    have hx : InRange (off v.1 (192 * u)) (192 * 1) x := hx
    obtain ⟨p1, p2, p3⟩ := state_part he H S (a := u) (n := 1) (by omega) hx
    have hbz : InRange v.1 (192 * (4 * quarterOf c r i d)) x := by
      have := (own_live hk (.tail _ b1)).2.1
      unfold NoWrap at this
      have z5 := (S.at_.sizes he H).2.2.2.2.1
      exact (inRange_iff (by simp only at this; omega)).mpr (by omega)
    refine ⟨.inr (.inl hbz), got (.inr (.inl hbz)), fun hy ↦ ?_, fun w hw hy ↦ slot_ne b1 (own_eq hk (.head _) (.tail _ b1) (hsl w hw x hy) p1)⟩
    rcases objs (.tail _ b1) p1 hy with e | hy
    · exact b3 e
    · have := (state_part he H S (by omega) hy).2.1
      omega

end

end

#guard_axioms fold_byte
#guard_axioms fold_places

end ProverAsm.Bus.X64.Table.Prove.Bind
