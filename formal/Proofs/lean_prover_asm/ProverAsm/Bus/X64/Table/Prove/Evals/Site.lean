module

public import ProverAsm.Bus.X64.Table.Prove.DispStep
public import ProverAsm.Bus.X64.Table.Prove.Disp.Sites
public import ProverAsm.Bus.X64.Table.Prove.Evals.Serial
public import ProverAsm.Bus.X64.Table.Jobs.Evals
import ProverAsm.Bus.X64.Table.Jobs.EvalsClaims
import ProverAsm.Bus.X64.Table.Jobs.Share
import ProverAsm.Bus.X64.Table.Prove.Disp.EvalsOk
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The values of a table's columns by the pool (5147 to 5258)

- `jobOf`: the job of the claims, its environment in the frame. `in_at`: its memory at the site's start.
- `evals_pt`, `evals_to`: the site's state before the publication, and the job there.
- `evals_site`: the dispatch, to the place where the values are computed and `IN_TASK` is still set, or to a refused allocation of a claim.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Evals

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Commit.MleEvalPar (mleValue)
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Runtime.X64.DispSite ProverAsm.Bus.X64.Table.Prove.Disp
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The job**: the environment at 1488 of the frame, its words at 1536, 640 and 704. -/
def jobOf (c : TCall) (i : Nat) (P : Ptrs) (d : Driver) (evp : BitVec 64) : EvalsJob where
  data := gf c.m0 1488
  w := gf c.m0 1536
  o := gf c.m0 640
  clo := gf c.m0 704
  out := evp
  slice := sliceOf c i
  colP := colP c i
  chiP := P.chi
  cols := (inp c i).cols
  point := pointOf c d i

/-- The claims' stack: the trampoline's frame, `mle_eval`'s, and the runtime's budget. -/
abbrev evalsStack (c : TCall) : Nat := evalsFrame + mleFrame + c.rt.budget

/-- The bytes of the job. -/
def jobJ [Kraken.Labels] (y : EvalsJob) (q : BitVec 64) : Prop := InRegions y.objs q ∨ InRange y.out (24 * y.cols.length) q

/-- What the claims leave: every value in its place. -/
def AllVals (y : EvalsJob) (d : DataMem) : Prop := ∀ t < y.cols.length, BytesAt d (y.outA t) (mleValue (y.cols.getD t []) y.point).toBytes

end

section
variable [Host] {c : TCall} {k i Sd : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res evp : BitVec 64} {cb : List ClaimBufs} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {m s : MachineData}

/-- **Each object that the claims read** is a part of the frame that the site does not write, a part of a held block, or read-only data of the call. -/
theorem objs_kind (he : Entry c) (h : Busy c i σ' lines P d res cb evp sp bytes pv s) {r : BitVec 64 × Nat} (hr : r ∈ (jobOf c i P d evp).objs) :
    (∃ o n, r = (gf c.m0 o, n) ∧ (o, n) ∈ [(1488, 8), (1536, 16), (640, 8), (704, 32)]) ∨ (r.1 = P.chi ∧ r.2 ≤ 24 * c.a.n) ∨ r ∈ inputs c ++ consts := by
  obtain ⟨-, n1, htau, -⟩ := Entry.inp_sizes he h.mid.lt
  have hpl := Entry.point_length he h.mid.lt h.mid.run
  have hsl := (col_at he h.mid.lt (Entry.inp_sizes he h.mid.lt).1).2.2.2.2.2.1
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [EvalsJob.chain, Chain.regions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact .inl ⟨1488, 8, rfl, by decide⟩
      · exact .inl ⟨1536, 16, rfl, by decide⟩
      · exact .inl ⟨640, 8, rfl, by decide⟩
      · exact .inl ⟨704, 32, rfl, by decide⟩
      · refine .inr (.inr (List.mem_append_left _ ?_))
        have e : ∀ (l : List (List K)) (n : Nat), (((l.zipIdx n).flatMap fun c' : List K × Nat ↦ [(colP c i c'.2).toNat, c'.1.length]).length) = 2 * l.length := fun l ↦ by
          induction l with
          | nil => exact fun _ ↦ rfl
          | cons a l ih => exact fun n ↦ by rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons, List.length_cons, List.length_nil]; omega
        show (sliceOf c i, 8 * (((inp c i).cols.zipIdx).flatMap fun c' : List K × Nat ↦ [(colP c i c'.2).toNat, c'.1.length]).length) ∈ _
        rw [e, ← Nat.mul_assoc]
        exact hsl
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr (.inl ⟨rfl, by show 24 * (pointOf c d i).length ≤ _; omega⟩)
      · obtain ⟨⟨col, t⟩, ht, rfl⟩ := List.mem_map.mp hr
        obtain ⟨t', ht', e⟩ := List.mem_iff_getElem.mp ht
        rw [List.length_zipIdx] at ht'
        rw [List.getElem_zipIdx, Nat.zero_add] at e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        subst e2
        have hc := (col_at he h.mid.lt ht').2.2.2.2.2.2
        have e3 : col = colOf c i t' := e1.symm.trans (List.getElem_eq_getD _)
        exact .inr (.inr (List.mem_append_left _ (e3 ▸ hc)))
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    exact .inr (.inr (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, evals_tables u hu, rfl⟩))))))

/-- A byte of a region that is apart from the GOT slots. -/
theorem got_point {a q : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) : GotApart q 1 := fun l hl j hj hx ↦ h l hl j hj (by rw [task_byte hx]; exact hq)

omit [Host] in
/-- The word of the slice's list of addresses and lengths. -/
theorem slice_words {dm : DataMem} {a : BitVec 64} {f : Nat → BitVec 64} : ∀ (l : List (List K)) (n : Nat), (∀ t (h : t < l.length), ProverAsm.Runtime.WordAt dm (off a (16 * (n + t))) 8 (f (n + t)).toNat ∧
      ProverAsm.Runtime.WordAt dm (off a (16 * (n + t) + 8)) 8 l[t].length) →
    ∀ j (h : j < ((l.zipIdx n).flatMap fun c : List K × Nat ↦ [(f c.2).toNat, c.1.length]).length), ProverAsm.Runtime.WordAt dm (off a (16 * n + 8 * j)) 8 ((l.zipIdx n).flatMap fun c : List K × Nat ↦ [(f c.2).toNat, c.1.length])[j]
  | [], _, _, j, h => absurd h (Nat.not_lt_zero j)
  | x :: l, n, hw, j, h => by
    simp only [List.zipIdx_cons, List.flatMap_cons] at h ⊢
    have h0 := hw 0 (Nat.zero_lt_succ _)
    match j, h with
    | 0, _ => simpa using h0.1
    | 1, _ => simpa using h0.2
    | j + 2, h =>
      have := slice_words l (n + 1) (fun t ht ↦ by
        have := hw (t + 1) (Nat.succ_lt_succ ht)
        rw [show n + (t + 1) = n + 1 + t by omega] at this
        exact this) j (by simpa using h)
      rw [show 16 * n + 8 * (j + 2) = 16 * (n + 1) + 8 * j by omega]
      simpa using this

omit [Host] in
/-- The point's block. -/
theorem chi_block (hn : 0 < c.a.n) : (P.chi, 24 * c.a.n) ∈ P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1 :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨.tail _ (.head _), by simp only [decide_eq_true_eq]; omega⟩)))

section
variable (he : Entry c) (H : HomeC c) (h : Busy c i σ' lines P d res cb evp sp bytes pv s)
include he H h

/-- **A byte of the job** is one that a claim may use, and none of a GOT slot. -/
theorem j_byte (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) {q : BitVec 64} (hq : jobJ (jobOf c i P d evp) q) :
    JobByte evalsSite σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) s)) (gf c.m0 0) Sd lines σ' s q ∧ GotApart q 1 := by
  have hk := h.mid.keptC H
  have ts := taskStep_clr h.some
  have hd := H.depth
  have hr0 := H.rsp
  have eB : LocalArea.bytes = 3840 := rfl
  have hg : (gf c.m0 0).toNat = (rspOf c.m0).toNat - depth c.m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have fst : ∀ q, FrW evalsSite (gf c.m0 0) q → scratchRet c.m0 c.S q := fun q ⟨x, hx, hin⟩ ↦ by
    have h2 : x.1 + x.2 ≤ 3840 := (by decide : ∀ x ∈ evalsSite.frW, x.1 + x.2 ≤ 3840) x hx
    have e : (gf c.m0 0 + BitVec.ofNat 64 x.1).toNat = (gf c.m0 0).toNat + x.1 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hin
    exact H.stkR.mpr (by omega)
  have ownb : ∀ {b : BitVec 64 × Nat}, b ∈ P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1 → InRange b.1 b.2 q →
      JobByte evalsSite σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) s)) (gf c.m0 0) Sd lines σ' s q ∧ GotApart q 1 := fun {b} hb hx ↦ by
    have hns := hk.own_stk H hb hx
    exact ⟨hk.mine_byte H hS ts (.inr (.inr ⟨b, hb, hx⟩)) (fun hy ↦ hns (H.stkR.mpr (by omega))) fun hy ↦ hns (fst q hy), got_point (rd_own H hk h.some hb (Nat.le_refl _)).got hx⟩
  rcases hq with ⟨r, hr, hq⟩ | hq
  swap
  · exact ownb (b := (evp, 24 * ncols c i)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))) hq
  rcases objs_kind he h hr with ⟨o, n, rfl, ho⟩ | ⟨e1, e2⟩ | hr
  · have ho' : o + n ≤ 3840 ∧ ∀ x ∈ evalsSite.frW, o + n ≤ x.1 ∨ x.1 + x.2 ≤ o := (by decide : ∀ p ∈ [((1488 : Nat), (8 : Nat)), (1536, 16), (640, 8), (704, 32)], p.1 + p.2 ≤ 3840 ∧ ∀ x ∈ evalsSite.frW, p.1 + p.2 ≤ x.1 ∨ x.1 + x.2 ≤ p.1) (o, n) ho
    have hv := H.gf_nat (o := o) (by omega)
    rw [inRange_iff (by simp only; omega)] at hq
    simp only at hq
    have hst : scratchRet c.m0 c.S q := H.stkR.mpr (by omega)
    refine ⟨hk.mine_byte H hS ts (.inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩) (by omega) fun ⟨x, hx, hin⟩ ↦ ?_, fun l hl j hj hx ↦ H.rt.2.2.2.2.2 l hl j hj (by rw [task_byte hx]; exact hst)⟩
    have h2 : x.1 + x.2 ≤ 3840 := (by decide : ∀ x ∈ evalsSite.frW, x.1 + x.2 ≤ 3840) x hx
    have e : (gf c.m0 0 + BitVec.ofNat 64 x.1).toNat = (gf c.m0 0).toNat + x.1 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hin
    have := ho'.2 x hx
    omega
  · have hq' : InRange P.chi (24 * c.a.n) q := by rw [e1] at hq; exact Nat.lt_of_lt_of_le hq e2
    have hn : 0 < c.a.n := by have := Nat.lt_of_le_of_lt (Nat.zero_le _) hq'; omega
    exact ownb (b := (P.chi, 24 * c.a.n)) (mid_blocks (chi_block hn)) hq'
  · have hm : ∀ t ∈ [r], t ∈ inputs c ++ consts := fun t ht ↦ List.mem_singleton.mp ht ▸ hr
    have hg' : GotApart r.1 r.2 := (he.regions.entry (inputs_sub hr)).2.2
    exact ⟨RoAt.job_byte H hk (he.ro.sub hm) (he.off_shared fun t ht ↦ inputs_sub (hm t ht)) (fun t ht ↦ List.mem_singleton.mp ht ▸ hg') hS (by decide) ts ⟨r, .head _, hq⟩, got_point hg' hq⟩

/-- **The job's memory** at the site's start. -/
theorem in_at : (jobOf c i P d evp).In s.dmem := by
  have hk := h.mid.keptC H
  have M := h.mid
  have hi := M.lt
  have hsm := he.small
  obtain ⟨n0, n1, htau, hlen⟩ := Entry.inp_sizes he hi
  have hpl := Entry.point_length he hi M.run
  have w := fun {o v : Nat} (ho : o < 3833) (hw : FW c (clr (itOf c) s) o v) ↦ (frame_busy H ho).mp hw
  have z : ∀ o v, ProverAsm.Runtime.WordAt s.dmem (gf c.m0 o) 8 v → ProverAsm.Runtime.WordAt s.dmem (off (gf c.m0 o) (8 * 0)) 8 v := fun o v hw ↦ by
    rwa [show off (gf c.m0 o) (8 * 0) = gf c.m0 o from BitVec.add_zero _]
  have z1 : ∀ o j v, ProverAsm.Runtime.WordAt s.dmem (gf c.m0 (o + j)) 8 v → ProverAsm.Runtime.WordAt s.dmem (off (gf c.m0 o) j) 8 v := fun o j v hw ↦ by
    rwa [show off (gf c.m0 o) j = gf c.m0 (o + j) from (gf_add c.m0 o j).symm]
  have hT := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun x hx ↦ ?_, fun t ht ↦ ?_, fun col hc ↦ by show _ = 2 ^ (pointOf c d i).length; rw [hpl]; exact hlen col hc, ?_, by show (pointOf c d i).length ≤ 63; omega, fun t ht ↦ ?_, (own_live hk (b := (evp, 24 * ncols c i))
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))))).2.1⟩
  · simp only [EvalsJob.chain, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · intro j hj
      match j, hj with
      | 0, _ => exact z _ _ (w (by decide) M.env.1)
    · intro j hj
      match j, hj with
      | 0, _ => exact z _ _ (w (by decide) M.env.2.1)
      | 1, _ => exact z1 1536 8 _ (w (by decide) M.env.2.2.1)
    · intro j hj
      match j, hj with
      | 0, _ => exact z _ _ (w (by decide) M.env.2.2.2)
    · intro j hj
      match j, hj with
      | 0, _ => exact z _ _ (w (by decide) M.clo.1)
      | 1, _ => exact z1 704 8 _ (w (by decide) M.clo.2.1)
      | 2, _ => exact z1 704 16 _ (w (by decide) M.clo.2.2.1)
      | 3, _ => exact z1 704 24 _ (show ProverAsm.Runtime.WordAt _ _ 8 (pointOf c d i).length from hpl ▸ w (by decide) M.clo.2.2.2)
    · intro j hj
      have := slice_words (dm := s.dmem) (a := sliceOf c i) (f := colP c i) (inp c i).cols 0 (fun t ht ↦ ?_) j hj
      · rw [Nat.mul_zero, Nat.zero_add] at this
        exact this
      have ht : t < ncols c i := ht
      obtain ⟨a1, a2, a3, -, -, a6, -⟩ := col_at he hi ht
      have r2 := (rd_ro he H hk h.some (r := (sliceOf c i, 16 * ncols c i)) (List.mem_append_left _ a6)).2
      have mv : ∀ o v, o + 8 ≤ 16 * ncols c i → UsizeAt c.m0.dmem (off (sliceOf c i) o) v → ProverAsm.Runtime.WordAt s.dmem (off (sliceOf c i) o) 8 v := fun o v ho hv ↦
        (ProverAsm.Bus.X64.wordAt_of_usizeAt hv).of_agree fun t ht ↦ r2 (off (sliceOf c i) o + BitVec.ofNat 64 t) (by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by simp only; omega))
      rw [Nat.zero_add]
      refine ⟨mv _ _ (by omega) a2, ?_⟩
      rw [show (inp c i).cols[t] = colOf c i t from List.getElem_eq_getD _]
      exact mv _ _ (by omega) a3
  · have ht : t < ncols c i := ht
    obtain ⟨-, -, -, a4, -, -, a7⟩ := col_at he hi ht
    have r2 := (rd_ro he H hk h.some (r := (colP c i t, 8 * (colOf c i t).length)) (List.mem_append_left _ a7)).2
    refine (show (inp c i).cols[t] = colOf c i t from List.getElem_eq_getD _) ▸ (?_ : KsAt s.dmem (colP c i t) (colOf c i t))
    have hlb : ((colOf c i t).flatMap K.toBytes).length = 8 * (colOf c i t).length := (flat_len _ 8 (fun _ ↦ rfl) _).symm
    exact ⟨a4.1, fun o ho ↦ (r2 _ (inRange_lt' (by rw [← hlb]; exact ho))).trans (a4.2 o ho)⟩
  · have hes := es_take M.finals.chi (inp c i).tau
    refine ⟨hes.1, fun o ho ↦ ?_⟩
    have hlb : ((pointOf c d i).flatMap E.toBytes).length = 24 * (pointOf c d i).length := (flat_len _ 24 (fun _ ↦ rfl) _).symm
    have hr := rd_own H hk h.some (mid_blocks (evp := evp) (i := i) (chi_block (by have ho' : o < ((pointOf c d i).flatMap E.toBytes).length := ho; rw [hlb] at ho'; omega))) (n := 24 * (pointOf c d i).length) (by simp only; omega)
    exact (clr_off (hr.byte _ (inRange_lt' (by rw [← hlb]; exact ho))).2.2.1).symm.trans (hes.2 o ho)
  · obtain ⟨⟨b1, b2⟩, -⟩ := hT.1 t (evals_tables t ht)
    have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ inputs c ++ consts :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, evals_tables t ht, rfl⟩))))
    exact ⟨fun o ho ↦ ((rd_ro he H hk h.some hr).2 _ (inRange_lt' ho)).trans (b1 o ho), b2⟩

/-- **Where the job's bytes lie.** -/
theorem places_at (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) : ProverAsm.Bus.X64.Table.Places c.T (ncols c i) (jobJ (jobOf c i P d evp)) (jobOf c i P d evp).objs (fun _ _ ↦ False) (jobOf c i P d evp).own := by
  have hk := h.mid.keptC H
  have hr0 := H.rsp
  have hd := H.depth
  have eB : LocalArea.bytes = 3840 := rfl
  have hevo : (evp, 24 * ncols c i) ∈ P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hew := (own_live hk hevo).2.1
  unfold NoWrap at hew
  simp only at hew
  refine ⟨fun r hr ↦ ?_, fun _ h ↦ .inl h, fun _ _ _ h ↦ h.elim, fun cl hc q ⟨t, ht, hq⟩ ↦ ?_⟩
  · rcases objs_kind he h hr with ⟨o, n, rfl, ho⟩ | ⟨e1, e2⟩ | hr
    · have ho' : o + n ≤ 3840 := (by decide : ∀ p ∈ [((1488 : Nat), (8 : Nat)), (1536, 16), (640, 8), (704, 32)], p.1 + p.2 ≤ 3840) (o, n) ho
      have hv := H.gf_nat (o := o) (by omega)
      unfold NoWrap
      simp only
      omega
    · by_cases hn : 0 < c.a.n
      · have := (own_live hk (mid_blocks (evp := evp) (i := i) (chi_block (c := c) (P := P) (res := res) (cb := cb) (pv := pv) hn))).2.1
        unfold NoWrap at this ⊢
        simp only at this
        rw [e1]
        omega
      · have := P.chi.isLt
        unfold NoWrap
        rw [e1]
        omega
    · exact (he.ro.off r hr).1
  · have ht' : t < ncols c i := by have := (ProverAsm.Bus.X64.Table.mem_tasksOf.mp ht); have := hc.2.1; omega
    have e : (off evp (24 * t)).toNat = evp.toNat + 24 * t := toNat_add_ofNat _ _ (by omega)
    have hqe : InRange evp (24 * ncols c i) q := by
      have hq : InRange (off evp (24 * t)) 24 q := hq
      rw [inRange_iff (by rw [e]; omega), e] at hq
      exact (inRange_iff (by omega)).mpr (by omega)
    obtain ⟨-, hgot⟩ := j_byte he H h hS (q := q) (.inr hqe)
    refine ⟨.inr hqe, fun hx ↦ ?_, fun ⟨r, hr, hx⟩ ↦ ?_, fun _ _ h ↦ h⟩
    · obtain ⟨l, hl, -, hx⟩ := hx
      exact hgot l hl _ hx (by rw [eq_add_off]; exact inRange_self Nat.one_pos)
    · rcases objs_kind he h hr with ⟨o, n, rfl, ho⟩ | ⟨e1, e2⟩ | hr
      · have ho' : o + n ≤ 3840 := (by decide : ∀ p ∈ [((1488 : Nat), (8 : Nat)), (1536, 16), (640, 8), (704, 32)], p.1 + p.2 ≤ 3840) (o, n) ho
        have hv := H.gf_nat (o := o) (by omega)
        rw [inRange_iff (by simp only; omega)] at hx
        simp only at hx
        exact hk.own_stk H hevo hqe (H.stkR.mpr (by omega))
      · rw [e1] at hx
        have hx' : InRange P.chi (24 * c.a.n) q := Nat.lt_of_lt_of_le hx e2
        have hn : 0 < c.a.n := by have := Nat.lt_of_le_of_lt (Nat.zero_le _) hx'; omega
        obtain ⟨h1, h2⟩ := keep_blocks (own_nodup hk) rfl (chi_block (c := c) (P := P) (res := res) (cb := cb) (pv := pv) hn)
        exact h2 (own_eq hk h1 hevo hx' hqe)
      · have h0 : 0 < r.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
        exact not_both_of_apart (he.ro_own H hk hr h0 hevo) (he.ro.off r hr).1 (own_live hk hevo).2.1 hx hqe

/-- **The site's state before the publication.** -/
theorem evals_pt (hT : 2 ≤ c.T) (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) :
    Pt evalsSite c.rt (LocalArea.bytes + (Sd + drainFrame + 8)) σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) s)) (gf c.m0 0) Sd lines σ' s :=
  (h.mid.keptC H).pt H (Entry.siteHome he (v := (tableCollectVtableLabel, _)) (.tail _ (.tail _ (.head _)))) hT hS rfl rfl (taskStep_clr h.some)

/-- **The job at the site.** -/
theorem evals_to {ke km kp kl kf kd : Nat} (hp : Placed ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code ke) (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp) (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl) (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hSd : evalsStack c ≤ Sd)
    (hgp : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) (hhu : HoleUnmapped c.m0.dmem) (hT : 2 ≤ c.T) (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) :
    JobTo evalsSite c.rt (LocalArea.bytes + (Sd + drainFrame + 8)) σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) s)) (gf c.m0 0) Sd lines σ'
      ⟨gf c.m0 1488, addrOf evalsSite.vt, ncols c i, Host.addrOf (ke + 0)⟩ (jobJ (jobOf c i P d evp)) (fun _ ↦ InRegions (jobOf c i P d evp).objs) (jobOf c i P d evp).own
      (fun _ dm _ _ ↦ AllVals (jobOf c i P d evp) dm) (InRange evp (24 * ncols c i)) (ClaimNull (evalsCalls km kp)) s := by
  have hk := h.mid.keptC H
  have V := Entry.siteHome he (v := (tableCollectVtableLabel, _)) (.tail _ (.tail _ (.head _)))
  obtain ⟨n0, n1, -, -⟩ := Entry.inp_sizes he h.mid.lt
  have hevo : (evp, 24 * ncols c i) ∈ P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hpl' := places_at he H h hS
  have hin := in_at he H h
  have hVt := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have own_in : ∀ cl q, ClaimOf c.T (ncols c i) cl → (jobOf c i P d evp).own cl q → InRange evp (24 * ncols c i) q := fun cl q hc ⟨t, ht, hq⟩ ↦ by
    have hew := (own_live hk hevo).2.1
    unfold NoWrap at hew
    simp only at hew
    have ht' : t < ncols c i := by have := (ProverAsm.Bus.X64.Table.mem_tasksOf.mp ht); have := hc.2.1; omega
    have e : (off evp (24 * t)).toNat = evp.toNat + 24 * t := toNat_add_ofNat _ _ (by omega)
    have hq : InRange (off evp (24 * t)) 24 q := hq
    rw [inRange_iff (by rw [e]; omega), e] at hq
    exact (inRange_iff (by omega)).mpr (by omega)
  refine
    { data := gf_add c.m0 0 1488 ▸ (by rw [Nat.zero_add])
      vtable := rfl
      entry := ?_
      tasks := ?_
      small := (by show ncols c i < 2 ^ 62; omega)
      byte := fun q hq ↦ (j_byte he H h hS hq).1
      reads := fun _ q _ hq ↦ .inl (.inl hq)
      writes := fun cl q hc hq ↦ ⟨.inr (own_in cl q hc hq), own_in cl q hc hq⟩
      wr := fun q hq ↦ ?_
      run := fun {o m slot out J₀ I} hA hm hmap hJ ↦ ?_ }
  · have hl : Kraken.label! _ = Host.addrOf (ke + 0) := hp.label (j := 0) rfl
    have := RoAt.vtablesAt (vs := tableVtables ++ fillEqVtables) H hk (he.ro.sub fun r hr ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hr))) hVt (tableCollectVtableLabel, _) (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
    rw [← hl]
    exact this
  · have hw := (frame_busy H (by decide)).mp h.mid.len
    show ncols c i = (BitVec.ofNat 64 (wordOf s.dmem (gf c.m0 0 + BitVec.ofNat 64 256) 8)).toNat
    rw [← gf_add, Nat.zero_add, show wordOf s.dmem (gf c.m0 256) 8 = ncols c i from hw.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨f1, f2⟩ := own_free H hk V hT hS hevo hq
    exact ⟨f1, (j_byte he H h hS (.inr hq)).1.pool, f2⟩
  · have hin' : (jobOf c i P d evp).In m.dmem := hin.agree hpl'.noWrap fun q hq ↦ hm q (.inl hq)
    have hE : ProverAsm.Bus.X64.Table.Entered c.rt ke ⟨gf c.m0 1488, addrOf evalsSite.vt, ncols c i, Host.addrOf (ke + 0)⟩ (jobOf c i P d evp).data (jobOf c i P d evp).cols.length (evalsFrame + mleFrame) Sd c.rt.budget :=
      ⟨rfl, rfl, rfl, by show ncols c i < 2 ^ 64; omega, hSd, Nat.le_refl _⟩
    obtain ⟨N, hrun⟩ := evals_claims hp hpe hpp hpl hpf hpd (jobOf c i P d evp) c.rt Sd c.rt.budget c.T c.sc.tbs _ c.cell (jobJ (jobOf c i P d evp)) m.dmem (ClaimNull (evalsCalls km kp)) (fun _ h ↦ h) hE hin' hpl'
      ⟨hgp, fun q hq ↦ (j_byte he H h hS hq).2⟩
    refine (ClaimRunSlots.dispatch hd hA hrun (evals_use _ _ _ _ hin' hpl') hJ (fun q hq ↦ ?hole) (fun hx ↦ False.elim hx)).mono fun st hx ↦ hx.imp_right fun ⟨a, b, w, γ, hγ⟩ ↦ ?done
    case hole =>
      rw [← Option.not_isSome, hmap q, ← clr_some h.some, Option.not_isSome]
      exact hk.hole q hq (hhu q hq)
    case done =>
      obtain ⟨-, -, -, -, -, hγ⟩ := hγ.out
      obtain ⟨h1, h2⟩ := job_end (sc := { c.sc with lines := lines }) (Wr := InRange evp (24 * ncols c i)) (Ends := AllVals (jobOf c i P d evp)) rfl rfl (there_wp hA.there) hγ own_in fun cs ht hcs t htN ↦ by
        obtain ⟨cl, hc, h3⟩ := tiles_task ht (Nat.zero_le _) htN
        obtain ⟨-, bs, -, hQ⟩ := hcs cl hc
        exact hQ t (ProverAsm.Bus.X64.Table.mem_tasksOf.mpr ⟨h3.1, by omega⟩)
      exact ⟨a, b, w, h1, h2⟩

end

/-- **The dispatch**: from the test of `POOL` to the clear of `IN_TASK`, with every value in its place; or an allocation of a claim was refused. -/
public theorem evals_site {ke km kp kl kf kd : Nat} (he : Entry c) (hpc : Placed tableCode k) (hp : Placed ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code ke) (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp) (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl) (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hSd : evalsStack c ≤ Sd)
    (hgp : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) (hhu : HoleUnmapped c.m0.dmem) (hS : Sd + drainFrame + 3840 + 120 ≤ c.S) :
    Stretch k 5147 (fun m ↦ Busy c i σ' lines P d res cb evp sp bytes pv m ∧ Regs c i P evp m ∧ 2 ≤ c.T ∧ 2 ≤ ncols c i)
      fun st ↦ At k 5258 (fun m ↦ ∃ σ1 l1, Busy c i σ1 l1 P d res cb evp sp bytes pv m ∧ reg m .r13 = BitVec.ofNat 64 i ∧ reg m .r12 = BitVec.ofNat 64 (24 * ncols c i) ∧ reg m .rax = itOf c ∧
        Statement.Bus.EsAt (clr (itOf c) m).dmem evp (evalsAt d i)) st ∨ ClaimNull (evalsCalls km kp) st := by
  rintro m ⟨h, g, hT, -⟩
  have H : HomeC c := he.home (by omega)
  have eB : LocalArea.bytes = 3840 := rfl
  have hdp := H.depth
  have hS' : Sd + drainFrame + 8 + depth c.m0 ≤ c.S := by omega
  have V := Entry.siteHome he (v := (tableCollectVtableLabel, _)) (.tail _ (.tail _ (.head _)))
  have hk := h.mid.keptC H
  have hevo : (evp, 24 * ncols c i) ∈ P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hexits : AllocExits (evalsCalls km kp) := fun s hs st he ↦ by
    simp only [evalsCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact .inr he
  have hb : c.rt.budget ≤ Sd + drainFrame := by unfold evalsStack at hSd; omega
  refine (site_to evalsSite_ok hpc (evals_pt he H h hT hS') (s := ⟨m, _⟩) rfl (hk.rsp.trans H.gf0.symm) hk.df hb (claimNull_ok hexits) (evals_to he H h hp hpe hpp hpl hpf hpd hd hSd hgp hhu hT hS')).mono fun st hst ↦ .inl (hst.symm.imp_left ?_)
  rintro ⟨σ1, l1, E⟩
  obtain ⟨k1, i1, s1⟩ := disp_stay (bs := P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1) H hk h.some V evalsSite_ok hT hS' rfl (.head _) E (fun q hq ↦ ⟨_, hevo, hq⟩) fun b hb ↦
    let ⟨h1, h2⟩ := keep_blocks (own_nodup hk) rfl hb
    ⟨h1, fun q hq hx ↦ h2 (own_eq hk h1 hevo hq hx)⟩
  have hM := h.mid.stay he H s1 k1 fun _ hb ↦ hb
  have hr := fun p hp ↦ E.regs p hp
  refine ⟨E.pc, σ1, l1, ⟨hM, i1, s1.word (os := [480]) (by decide) (by decide) h.tables⟩, (hr (.r13, .kept) (.tail _ (.head _))).trans g.r13, (hr (.r12, .wsav 192 1) (.tail _ (.tail _ (.tail _ (.head _))))).trans g.r12, (hr (.rax, .rel 32) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans ?_, ?_⟩
  · have hw := (frame_busy H (by decide)).mp h.mid.words.inTask
    show BitVec.ofNat 64 (wordOf m.dmem (gf c.m0 0 + BitVec.ofNat 64 32) 8) = itOf c
    rw [← gf_add, Nat.zero_add, show wordOf m.dmem (gf c.m0 32) 8 = (itOf c).toNat from hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · obtain ⟨_, dm, hend, -, -, hJ, -, -⟩ := E.ends
    have hel : (evalsAt d i).length = ncols c i := by rw [Entry.evals_eq he h.mid.lt h.mid.run, List.length_map]
    have hew := (own_live k1 hevo).2.1
    refine es_each (by rw [hel]; exact hew) fun t ht o ho ↦ ?_
    have ht' : t < ncols c i := hel ▸ ht
    have hv := hend t ht'
    have e : (evalsAt d i)[t] = mleValue ((inp c i).cols.getD t []) (pointOf c d i) := by
      simp only [Entry.evals_eq he h.mid.lt h.mid.run, List.getElem_map]
      exact congrArg (mleValue · _) (List.getElem_eq_getD _)
    have hin : InRange evp (24 * ncols c i) (off evp (24 * t) + BitVec.ofNat 64 o) := by
      have ho' : o < 24 := ho
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
    rw [clr_off fun e ↦ k1.own_task H hevo (by rw [e] at hin; exact hin), hJ _ (.inr hin)]
    simp only [e]
    exact hv o (show o < 24 from ho)

end

#guard_axioms evals_site

end ProverAsm.Bus.X64.Table.Prove.Evals
