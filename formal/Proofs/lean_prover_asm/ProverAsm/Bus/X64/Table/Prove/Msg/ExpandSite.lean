module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Swept
public import ProverAsm.Runtime.ClaimAlloc
import ProverAsm.Bus.X64.Table.Prove.DispStep
import ProverAsm.Bus.X64.Table.Prove.Msg.Env
import ProverAsm.Bus.X64.Table.Prove.Disp.ExpandOk
import ProverAsm.Bus.X64.Table.Jobs.ExpClaims
import ProverAsm.Bus.X64.Table.Jobs.Share
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Heavy

/-!
# A table's first active round: `expand`'s job by the pool (2230 to 2351)

- `j_byte`, `places_at`: where the job's bytes lie.
- `expand_pt`, `expand_to`: the site's state before the publication, and the job there.
- `expand_site`: the dispatch, to the cut where the thread would be after the job by itself, or to a refused allocation of a claim.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Runtime.X64.DispSite ProverAsm.Bus.X64.Table.Prove.Disp
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

/-- The bytes of the job. -/
@[expose] public def jobJ [Kraken.Labels] (y : ExpandJob) (q : BitVec 64) : Prop := InRegions y.objs q ∨ Made y q

/-- What the job leaves: the slots and the state, and the blocks in the slots, which the thread may hold from then on. -/
structure Left [Kraken.Labels] (y : ExpandJob) (n T : Nat) (σ0 : RtState) (l0 : Nat → BitVec 64 × Nat) (d0 d : DataMem) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) : Prop where
  done : ∃ cs, SlotsDone y n cs d
  held : ∀ w < y.T, ∀ b ∈ y.K.H w d, b ∈ σ1.live ∧ (∀ q, InRange b.1 b.2 q → RtMem σ0 T l0 d0 q) ∧ ∀ i < T, b ∉ lineTok (l1 i)
  apart : ∀ w < y.T, ∀ w' < y.T, w ≠ w' → ∀ b ∈ y.K.H w d, b ∉ y.K.H w' d

section
variable [Host] {c : TCall} {k r i Sd : Nat} {g q v s : BitVec 64} {rs : List (BitVec 64)} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m : MachineData}

/-- A byte of a region that is apart from the GOT slots. -/
theorem got_point {a x : BitVec 64} {n : Nat} (h : GotApart a n) (hx : InRange a n x) : GotApart x 1 := fun l hl j hj hy ↦ h l hl j hj (by rw [task_byte hy]; exact hx)

section
variable (he : Entry c) (H : HomeC c) (h : Busy c r i g q rs v s σ' lines P d sp bytes pv m)
include H h

/-- The two blocks that the claims write, and that no other held block is one of them. -/
theorem made_blocks : (v, 384 * sideOf c r i d) ∈ ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv ∧ (s, slotBytes * c.T) ∈ ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv ∧
    (v, 384 * sideOf c r i d) ≠ (s, slotBytes * c.T) ∧
    ∀ b ∈ ownE c i g q rs [] P d pv, b ∈ ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv ∧ b ≠ (v, 384 * sideOf c r i d) ∧ b ≠ (s, slotBytes * c.T) := by
  have hn := own_nodup (h.keptC H)
  have hp : (ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv).Perm ((s, slotBytes * c.T) :: (v, 384 * sideOf c r i d) :: ownE c i g q rs [] P d pv) := ownE_two.trans (.cons _ ownE_cons)
  obtain ⟨n1, n2⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hn)
  obtain ⟨n3, -⟩ := List.nodup_cons.mp n2
  exact ⟨hp.mem_iff.mpr (.tail _ (.head _)), hp.mem_iff.mpr (.head _), fun e ↦ n1 (e ▸ .head _), fun b hb ↦ ⟨hp.mem_iff.mpr (.tail _ (.tail _ hb)), fun e ↦ n3 (e ▸ hb), fun e ↦ n1 (.tail _ (e ▸ hb))⟩⟩

/-- A byte that the claims write is in one of two blocks. -/
theorem made_reg {x : BitVec 64} (hx : Made (jobX c r i g q rs v s P d) x) : ∃ b ∈ ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv, InRange b.1 b.2 x ∧ (b = (v, 384 * sideOf c r i d) ∨ b = (s, slotBytes * c.T)) := by
  obtain ⟨b1, b2, -⟩ := made_blocks H h
  rcases hx with hx | hx
  · exact ⟨_, b2, hx, .inr rfl⟩
  · exact ⟨_, b1, by have hx : InRange v (192 * (2 * sideOf c r i d)) x := hx; rwa [← Nat.mul_assoc] at hx, .inl rfl⟩

include he

/-- **A byte of the job** is one that a claim may use, none of a GOT slot, and not `IN_TASK`. -/
theorem j_byte (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) {x : BitVec 64} (hx : jobJ (jobX c r i g q rs v s P d) x) :
    JobByte expandSite σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) m)) (gf c.m0 0) Sd lines σ' m x ∧ GotApart x 1 ∧ x ≠ itOf c := by
  have hk := h.keptC H
  have ts := taskStep_clr h.some
  have hd := H.depth
  have hr0 := H.rsp
  have eB : LocalArea.bytes = 3840 := rfl
  have hg : (gf c.m0 0).toNat = (rspOf c.m0).toNat - depth c.m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have fst : ∀ x, FrW expandSite (gf c.m0 0) x → scratchRet c.m0 c.S x := fun x ⟨y, hy, hin⟩ ↦ by
    have h2 : y.1 + y.2 ≤ 3840 := (by decide : ∀ x ∈ expandSite.frW, x.1 + x.2 ≤ 3840) y hy
    have e : (gf c.m0 0 + BitVec.ofNat 64 y.1).toNat = (gf c.m0 0).toNat + y.1 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hin
    exact H.stkR.mpr (by omega)
  have ownb : ∀ {b : BitVec 64 × Nat}, b ∈ ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv → InRange b.1 b.2 x →
      JobByte expandSite σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) m)) (gf c.m0 0) Sd lines σ' m x ∧ GotApart x 1 ∧ x ≠ itOf c := fun {b} hb hx ↦ by
    have hns := hk.own_stk H hb hx
    exact ⟨hk.mine_byte H hS ts (.inr (.inr ⟨b, hb, hx⟩)) (fun hy ↦ hns (H.stkR.mpr (by omega))) fun hy ↦ hns (fst x hy), got_point (Evals.rd_own H hk h.some hb (Nat.le_refl _)).got hx, fun e ↦ hk.own_task H hb (by rw [e] at hx; exact hx)⟩
  rcases hx with ⟨t, ht, hx⟩ | hx
  swap
  · obtain ⟨b, hb, hin, -⟩ := made_reg H h hx
    exact ownb hb hin
  rcases objs_kind he H h.slots ht with ⟨o, n, rfl, ho⟩ | ht | ht
  · have ho' : o + n ≤ 3840 ∧ ∀ x ∈ expandSite.frW, o + n ≤ x.1 ∨ x.1 + x.2 ≤ o := (by decide : ∀ p ∈ expFr, p.1 + p.2 ≤ 3840 ∧ ∀ x ∈ expandSite.frW, p.1 + p.2 ≤ x.1 ∨ x.1 + x.2 ≤ p.1) (o, n) ho
    have hv := H.gf_nat (o := o) (by omega)
    rw [inRange_iff (by simp only; omega)] at hx
    simp only at hx
    have hst : scratchRet c.m0 c.S x := H.stkR.mpr (by omega)
    refine ⟨hk.mine_byte H hS ts (.inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩) (by omega) fun ⟨y, hy, hin⟩ ↦ ?_, fun l hl j hj hx ↦ H.rt.2.2.2.2.2 l hl j hj (by rw [task_byte hx]; exact hst),
      fun e ↦ H.taskOff.1 (show scratchRet c.m0 c.S (itOf c) from e ▸ hst)⟩
    have h2 : y.1 + y.2 ≤ 3840 := (by decide : ∀ x ∈ expandSite.frW, x.1 + x.2 ≤ 3840) y hy
    have e : (gf c.m0 0 + BitVec.ofNat 64 y.1).toNat = (gf c.m0 0).toNat + y.1 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hin
    have := ho'.2 y hy
    omega
  · obtain ⟨b, hb, hin⟩ := ht.2 x hx
    exact ownb ((made_blocks H h).2.2.2 b hb).1 hin
  · have hm : ∀ u ∈ [t], u ∈ inputs c ++ consts := fun u hu ↦ List.mem_singleton.mp hu ▸ ht
    have hg' : GotApart t.1 t.2 := (he.regions.entry (inputs_sub ht)).2.2
    exact ⟨RoAt.job_byte H hk (he.ro.sub hm) (he.off_shared fun u hu ↦ inputs_sub (hm u hu)) (fun u hu ↦ List.mem_singleton.mp hu ▸ hg') hS (by decide) ts ⟨t, .head _, hx⟩, got_point hg' hx, (he.ro.free x ⟨t, ht, hx⟩).2.2.2⟩

/-- **Where the job's bytes lie.** -/
theorem places_at (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) :
    ProverAsm.Bus.X64.Table.Places c.T (tasksN c r) (jobJ (jobX c r i g q rs v s P d)) (jobX c r i g q rs v s P d).objs (jobX c r i g q rs v s P d).slotV (jobX c r i g q rs v s P d).own := by
  have hk := h.keptC H
  have hr0 := H.rsp
  have hd := H.depth
  have eB : LocalArea.bytes = 3840 := rfl
  obtain ⟨b1, b2, b3, b4⟩ := made_blocks H h
  have w1 : NoWrap (jobX c r i g q rs v s P d).slots (1280 * (jobX c r i g q rs v s P d).T) := (own_live hk b2).2.1
  have w2 : NoWrap (jobX c r i g q rs v s P d).base (192 * (2 * (jobX c r i g q rs v s P d).side)) := by
    have : NoWrap v (384 * sideOf c r i d) := (own_live hk b1).2.1
    show NoWrap v (192 * (2 * sideOf c r i d))
    rwa [← Nat.mul_assoc]
  have key : ∀ x, Made (jobX c r i g q rs v s P d) x → jobJ (jobX c r i g q rs v s P d) x ∧ ¬ HeapGot x ∧ ¬ InRegions (jobX c r i g q rs v s P d).objs x := fun x hx ↦ by
    obtain ⟨-, hgot, -⟩ := j_byte he H h hS (x := x) (.inr hx)
    obtain ⟨b, hb, hin, hbe⟩ := made_reg H h hx
    refine ⟨.inr hx, fun hy ↦ ?_, fun ⟨t, ht, hy⟩ ↦ ?_⟩
    · obtain ⟨l, hl, -, hy⟩ := hy
      exact hgot l hl _ hy (by rw [eq_add_off]; exact inRange_self Nat.one_pos)
    rcases objs_kind he H h.slots ht with ⟨o, n, rfl, ho⟩ | ht | ht
    · have ho' : o + n ≤ 3840 := (by decide : ∀ p ∈ expFr, p.1 + p.2 ≤ 3840) (o, n) ho
      have hv := H.gf_nat (o := o) (by omega)
      rw [inRange_iff (by simp only; omega)] at hy
      simp only at hy
      exact hk.own_stk H hb hin (H.stkR.mpr (by omega))
    · obtain ⟨b', hb', hin'⟩ := ht.2 x hy
      obtain ⟨m1, m2, m3⟩ := b4 b' hb'
      have e := own_eq hk m1 hb hin' hin
      exact hbe.elim (fun hb ↦ m2 (e.trans hb)) fun hb ↦ m3 (e.trans hb)
    · have h0 : 0 < t.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
      exact not_both_of_apart (he.ro_own H hk ht h0 hb) (he.ro.off t ht).1 (own_live hk hb).2.1 hy hin
  refine ⟨fun t ht ↦ ?_, fun _ h ↦ .inl h, fun w hw x hx ↦ key x (made_slot w1 hw hx), fun cl hc x ⟨t, ht, u, hu, hx⟩ ↦ ?_⟩
  · rcases objs_kind he H h.slots ht with ⟨o, n, rfl, ho⟩ | ht | ht
    · have ho' : o + n ≤ 3840 := (by decide : ∀ p ∈ expFr, p.1 + p.2 ≤ 3840) (o, n) ho
      have hv := H.gf_nat (o := o) (by omega)
      unfold NoWrap
      simp only
      omega
    · exact ht.1
    · exact (he.ro.off t ht).1
  · have hm := made_vec w2 hu hx
    refine ⟨(key x hm).1, (key x hm).2.1, (key x hm).2.2, fun w hw hy ↦ ?_⟩
    have i1 : InRange s (slotBytes * c.T) x := by
      unfold NoWrap at w1
      have e : (off s (1280 * w)).toNat = s.toNat + 1280 * w := toNat_add_ofNat _ _ (by have := s.isLt; have w1 : s.toNat + 1280 * c.T ≤ 2 ^ 64 := w1; have hw : w < c.T := hw; omega)
      have hy : InRange (off s (1280 * w)) 1184 x := hy
      have w1 : s.toNat + 1280 * c.T ≤ 2 ^ 64 := w1
      have hw : w < c.T := hw
      rw [inRange_iff (by rw [e]; omega), e] at hy
      show InRange s (1280 * c.T) x
      exact (inRange_iff (by omega)).mpr (by omega)
    have i2 : InRange v (384 * sideOf c r i d) x := by
      unfold NoWrap at w2
      have hu : u < 2 * sideOf c r i d := pairVecs_lt hu
      have w2 : v.toNat + 192 * (2 * sideOf c r i d) ≤ 2 ^ 64 := w2
      have e : (off v (192 * u)).toNat = v.toNat + 192 * u := toNat_add_ofNat _ _ (by have := v.isLt; omega)
      have hx : InRange (off v (192 * u)) 192 x := hx
      rw [inRange_iff (by rw [e]; omega), e] at hx
      exact (inRange_iff (by omega)).mpr (by omega)
    exact b3 (own_eq hk b1 b2 i2 i1)

omit he in
/-- **The site's state before the publication.** -/
theorem expand_pt (he : Entry c) (hT : 2 ≤ c.T) (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) :
    Pt expandSite c.rt (LocalArea.bytes + (Sd + drainFrame + 8)) σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) m)) (gf c.m0 0) Sd lines σ' m :=
  (h.keptC H).pt H (Entry.siteHome he (v := (expandVtableLabel, _)) (.head _)) hT hS rfl rfl (taskStep_clr h.some)

/-- **The job at the site.** -/
theorem expand_to {ke kn : Nat} (hp : Placed ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code ke) (hpn : Placed ProverX64V3Clmul.Bus.ExpandClosure2.code kn)
    (hem : Empties (clr (itOf c) m).dmem s c.T) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hSd : expandFrame + 40 ≤ Sd) (hb : expandFrame + c.rt.budget ≤ Sd) (hhu : HoleUnmapped c.m0.dmem) (hT : 2 ≤ c.T) (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) :
    JobTo expandSite c.rt (LocalArea.bytes + (Sd + drainFrame + 8)) σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) m)) (gf c.m0 0) Sd lines σ'
      ⟨gf c.m0 1472, addrOf expandSite.vt, tasksN c r, Host.addrOf (ke + 0)⟩ (jobJ (jobX c r i g q rs v s P d)) (fun _ ↦ InRegions (jobX c r i g q rs v s P d).objs) (jobX c r i g q rs v s P d).W
      (fun _ dm σ1 l1 ↦ Left (jobX c r i g q rs v s P d) (tasksN c r) c.T σ' lines (clr (itOf c) m).dmem dm σ1 l1) (Made (jobX c r i g q rs v s P d)) (ClaimNull (expandCalls ke)) m := by
  have hk := h.keptC H
  have V := Entry.siteHome he (v := (expandVtableLabel, _)) (.head _)
  obtain ⟨-, n1⟩ := tasks_le he h.slots.job
  have hpl' := places_at he H h hS
  have hin := in_at he H h.slots h.env hem
  have hVt := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨b1, b2, -, -⟩ := made_blocks H h
  have w1 : NoWrap (jobX c r i g q rs v s P d).slots (1280 * (jobX c r i g q rs v s P d).T) := hin.slotsEnd
  have w2 := hin.stateEnd
  have W_in : ∀ cl x, ClaimOf c.T (tasksN c r) cl → (jobX c r i g q rs v s P d).W cl x → Made (jobX c r i g q rs v s P d) x := fun cl x hc hx ↦
    hx.elim (made_slot w1 hc.2.2) fun ⟨_, _, _, hu, hx⟩ ↦ made_vec w2 hu hx
  refine
    { data := gf_add c.m0 0 1472 ▸ (by rw [Nat.zero_add])
      vtable := rfl
      entry := ?_
      tasks := ?_
      small := (by show tasksN c r < 2 ^ 62; omega)
      byte := fun q hq ↦ (j_byte he H h hS hq).1
      reads := fun _ q _ hq ↦ .inl (.inl hq)
      writes := fun cl q hc hq ↦ ⟨.inr (W_in cl q hc hq), W_in cl q hc hq⟩
      wr := fun q hq ↦ ?_
      run := fun {o m' slot out J₀ I} hA hm hmap hJ ↦ ?_ }
  · have hl : Kraken.label! _ = Host.addrOf (ke + 0) := hp.label (j := 0) rfl
    have := RoAt.vtablesAt (vs := tableVtables ++ fillEqVtables) H hk (he.ro.sub fun r hr ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hr))) hVt (expandVtableLabel, _) (List.mem_append_left _ (.head _))
    rw [← hl]
    exact this
  · have hw : FW c m 32 _ := (frame_busy H (by decide)).mp (h.slots.job.run.nat 8 rfl (Nat.lt_trans n1 (by decide)))
    show tasksN c r = (BitVec.ofNat 64 (wordOf m.dmem (gf c.m0 0 + BitVec.ofNat 64 32) 8)).toNat
    rw [← gf_add, Nat.zero_add, show wordOf m.dmem (gf c.m0 32) 8 = tasksN c r from hw.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans n1 (by decide))]
  · obtain ⟨b, hb, hin, -⟩ := made_reg H h hq
    obtain ⟨f1, f2⟩ := own_free H hk V hT hS hb hin
    exact ⟨f1, (j_byte he H h hS (.inr hq)).1.pool, f2⟩
  · have same : ∀ x, jobJ (jobX c r i g q rs v s P d) x → m'.dmem.get? x = (clr (itOf c) m).dmem.get? x := fun x hx ↦ (hm x hx).trans (clr_off (j_byte he H h hS hx).2.2).symm
    have hin' : (jobX c r i g q rs v s P d).In m'.dmem := hin.agree (fun x hx ↦ same x (.inl hx)) fun w hw x hx ↦ same x (.inr (made_slot w1 hw hx))
    have hE : ProverAsm.Bus.X64.Table.Entered c.rt ke ⟨gf c.m0 1472, addrOf expandSite.vt, tasksN c r, Host.addrOf (ke + 0)⟩ (jobX c r i g q rs v s P d).data (taskCount (jobX c r i g q rs v s P d).blocks taskBlocks) expandFrame Sd (max 40 c.rt.budget) :=
      ⟨rfl, rfl, rfl, by show tasksN c r < 2 ^ 64; omega, by omega, Nat.le_max_right _ _⟩
    have hrun := expand_claims hp hpn (jobX c r i g q rs v s P d) c.rt Sd (max 40 c.rt.budget) c.sc.tbs _ c.cell (jobJ (jobX c r i g q rs v s P d)) m'.dmem (ClaimNull (expandCalls ke)) (Nat.le_max_left _ _) (fun _ h ↦ h) hE hin' hpl'
    have hid : ∀ w < c.T, NoWrap (c.sc.tbs w + addrOf workerIdDtpoffLabel) 8 := fun w hw ↦ by
      rcases Nat.eq_zero_or_pos w with rfl | h0
      · obtain ⟨⟨-, -, -, -, e, hn, -⟩, -⟩ := H.ready
        exact e ▸ hn
      · exact (H.start hT).2.1.2 w h0 hw
    have hU := expand_use (jobX c r i g q rs v s P d) _ _ hin' hpl'
    refine (ClaimRunSlots.dispatch hd hA hrun hU hJ (fun q hq ↦ ?hole) fun _ ↦ hid).mono fun st hx ↦ hx.imp_right fun ⟨a, b, w, γ, hγ⟩ ↦ ?done
    case hole =>
      rw [← Option.not_isSome, hmap q, ← clr_some h.some, Option.not_isSome]
      exact hk.hole q hq (hhu q hq)
    case done =>
      obtain ⟨h1, h2⟩ := slot_end (sc := { c.sc with lines := lines }) (Wr := Made (jobX c r i g q rs v s P d)) (Ends := fun dm σ1 l1 ↦ Left (jobX c r i g q rs v s P d) (tasksN c r) c.T σ' lines (clr (itOf c) m).dmem dm σ1 l1)
        rfl rfl (there_wp hA.there) hγ W_in fun cs gs l' ht hcs hap hsl ↦
          { done := ⟨cs, ht, fun w hw ↦ (hsl w hw).1, fun cl hc ↦ (hcs cl hc).2.1⟩
            held := fun w hw b hb ↦ by
              obtain ⟨⟨cl, hc, -, hbc⟩, h2, h3⟩ := (hsl w hw).2 b hb
              refine ⟨h2, fun q hq ↦ (h3 q hq).imp_right (.imp_left fun hx ↦ ?_), ((hcs cl hc).2.2 b hbc).2⟩
              rwa [← Option.not_isSome, hmap q, ← clr_some h.some, Option.not_isSome] at hx
            apart := fun w hw w' hw' hne b hb hb' ↦ by
              obtain ⟨⟨cl, hc, e, hbc⟩, -⟩ := (hsl w hw).2 b hb
              obtain ⟨⟨cl', hc', e', hbc'⟩, -⟩ := (hsl w' hw').2 b hb'
              exact hap cl hc cl' hc' (fun e2 ↦ hne (by rw [← e, ← e', e2])) b hbc hbc' }
      exact ⟨a, b, w, h1, h2⟩

end

/-- **The dispatch**: from the test of `POOL` to the place after the job, `IN_TASK` still set; or an allocation of a claim was refused. -/
public theorem expand_site {ke kn : Nat} (he : Entry c) (hpc : Placed tableCode k) (hp : Placed ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code ke) (hpn : Placed ProverX64V3Clmul.Bus.ExpandClosure2.code kn)
    (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hSd : expandFrame + 40 ≤ Sd) (hb : expandFrame + c.rt.budget ≤ Sd) (hhu : HoleUnmapped c.m0.dmem) (hS : Sd + drainFrame + 3840 + 120 ≤ c.S) :
    Stretch k 2230 (fun m ↦ Busy c r i g q rs v s σ' lines P d sp bytes pv m ∧ Empties (clr (itOf c) m).dmem s c.T ∧ SlotRegs c s m ∧ 2 ≤ c.T ∧ 2 ≤ tasksN c r)
      fun st ↦ At k 2351 (fun m ↦ ∃ σ1 l1, Swept c r i g q rs v s σ1 l1 P d sp bytes pv m) st ∨ ClaimNull (expandCalls ke) st := by
  rintro m ⟨h, hem, hg, hT, -⟩
  have H : HomeC c := he.home (by omega)
  have eB : LocalArea.bytes = 3840 := rfl
  have hdp := H.depth
  have hS' : Sd + drainFrame + 8 + depth c.m0 ≤ c.S := by omega
  have V := Entry.siteHome he (v := (expandVtableLabel, _)) (.head _)
  have hk := h.keptC H
  obtain ⟨b1, b2, b3, b4⟩ := made_blocks H h
  have hexits : AllocExits (expandCalls ke) := fun s hs st he ↦ by
    simp only [expandCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact .inr he
  have hJo : ∀ x, Made (jobX c r i g q rs v s P d) x → x ≠ itOf c := fun x hx ↦ (j_byte he H h hS' (.inr hx)).2.2
  have hin := in_at he H h.slots h.env hem
  refine (site_to expandSite_ok hpc (expand_pt H h he hT hS') (s := ⟨m, _⟩) rfl (hk.rsp.trans H.gf0.symm) hk.df (by omega) (claimNull_ok hexits) (expand_to he H h hp hpn hem hd hSd hb hhu hT hS')).mono fun st hst ↦ .inl (hst.symm.imp_left ?_)
  rintro ⟨σ1, l1, E⟩
  have hW : ∀ x, Made (jobX c r i g q rs v s P d) x → InRegions (ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv) x := fun x hx ↦ let ⟨b, hb, hin, _⟩ := made_reg H h hx; ⟨b, hb, hin⟩
  obtain ⟨k1, i1, s1⟩ := disp_stay (bs := ownE c i g q rs [] P d pv) H hk h.some V expandSite_ok hT hS' rfl (.head _) E hW fun b hb ↦
    let ⟨m1, m2, m3⟩ := b4 b hb
    ⟨m1, fun x hx hy ↦ let ⟨b', hb', hin', e'⟩ := made_reg H h hy
      have e := own_eq hk m1 hb' hx hin'
      e'.elim (fun e' ↦ m2 (e.trans e')) fun e' ↦ m3 (e.trans e')⟩
  have hr := fun p hp ↦ E.regs p hp
  obtain ⟨_, dm, hend, -, -, hJ, -, -⟩ := E.ends
  have hJ' : ∀ x, Made (jobX c r i g q rs v s P d) x → (clr (itOf c) st.data).dmem.get? x = dm.get? x := fun x hx ↦ (clr_off (hJo x hx)).trans (hJ x (.inr hx))
  have hh := heldBy_keep hin.slotsEnd hJ'
  let hs := heldBy (jobX c r i g q rs v s P d) dm
  have hhs : ∀ b ∈ hs, b ∈ σ1.live ∧ (∀ x, InRange b.1 b.2 x → RtMem σ' c.T lines (clr (itOf c) m).dmem x) ∧ ∀ i < c.T, b ∉ lineTok (l1 i) := fun b hb ↦ by
    obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp hb
    exact hend.held w (List.mem_range.mp hw) b hb
  have hpos : ∀ b ∈ hs, 0 < b.2 := fun b hb ↦ (k1.la.2.2 b (hhs b hb).1).2.2.2.2.1
  have hp3 : (ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: hs) P d pv).Perm (ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv ++ hs) := by
    refine (ownE_cons.trans (.cons _ ownE_cons)).trans (.trans ?_ (List.Perm.append_right hs (ownE_cons.trans (.cons _ ownE_cons)).symm))
    refine .cons _ (.cons _ ?_)
    show (P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ hs) ++ pv.block 1).Perm (P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ []) ++ pv.block 1 ++ hs)
    simp only [List.append_assoc, List.append_nil]
    exact .append_left _ (.append_left _ (.append_left _ (.append_left _ List.perm_append_comm)))
  have hnd : hs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun w hw ↦ ?_, List.Pairwise.imp_of_mem (fun {w w'} hw hw' hne ↦ ?_) (List.nodup_range (n := c.T))⟩
    · show (if _ then _ else _ : List _).Nodup
      split
      · exact .nil
      · exact List.nodup_singleton _
    · exact fun b hb hb' ↦ hend.apart w (List.mem_range.mp hw) w' (List.mem_range.mp hw') hne b hb hb'
  have k2 : KeptC c (depth c.m0) σ1 l1 (ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: hs) P d pv) (clr (itOf c) st.data) := by
    refine disp_more H hk h.some V expandSite_ok hT hS' rfl E hW (fun b hb ↦ (List.mem_append.mp (hp3.mem_iff.mp hb)).imp_right fun hb ↦ ⟨(hhs b hb).1, (hhs b hb).2.1, fun hx ↦ ?_⟩) ?_
    · obtain ⟨j, hj, e⟩ := List.mem_map.mp hx
      refine (hhs b hb).2.2 j (List.mem_range.mp hj) ?_
      have h0 : 0 < (lineBlock (l1 j)).2 := by rw [show lineBlock (l1 j) = b from e]; exact hpos b hb
      unfold lineTok
      rw [ite_eq_left (Nat.pos_of_mul_pos_left (show 0 < (lineBlock (l1 j)).2 from h0))]
      exact List.mem_singleton.mpr e.symm
    · refine hp3.nodup_iff.mpr (List.nodup_append.mpr ⟨own_nodup hk, hnd, fun a ha b hb e ↦ ?_⟩)
      subst e
      exact hk.own_rt ha (inRange_self (hpos a hb)) ((hhs a hb).2.1 _ (inRange_self (hpos a hb)))
  refine ⟨E.pc, σ1, l1, ?_⟩
  have e14 : reg st.data .r14 = reg m .r14 := hr (.r14, .kept) (.tail _ (.head _))
  have e12 : reg st.data .r12 = reg m .r12 := hr (.r12, .kept) (.tail _ (.tail _ (.head _)))
  have rel : ∀ {o x : Nat}, o < 3833 → FW c (clr (itOf c) m) o x → BitVec.ofNat 64 (wordOf m.dmem (gf c.m0 0 + BitVec.ofNat 64 o) 8) = BitVec.ofNat 64 x := fun {o x} ho hw ↦ by
    rw [← gf_add, Nat.zero_add, show wordOf m.dmem (gf c.m0 o) 8 = x from ((frame_busy H ho).mp hw).2]
  have bv : ∀ a : BitVec 64, BitVec.ofNat 64 a.toNat = a := fun a ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨-, hT2⟩ := threads_few hk
  exact
    { buf := by rw [hh]; exact h.slots.job.buf.stay he H s1 k2 (fun _ hb ↦ hb) e14 e12
      done := let ⟨cs, hcs⟩ := hend.done; ⟨cs, hcs.keep hin.slotsEnd hin.stateEnd hJ'⟩
      words := ⟨s1.word (os := [1248]) (by decide) (by decide) h.slots.words.1, s1.word (os := [1064]) (by decide) (by decide) (h.env.nat 0 rfl (by omega)), s1.word (os := [1072]) (by decide) (by decide) (h.env.get 1 rfl)⟩
      align := h.slots.align
      some := i1
      regs := ⟨(hr (.r15, .rel 520) (.tail _ (.tail _ (.tail _ (.head _))))).trans ((rel (by decide) h.slots.words.2.2).trans (bv s)), (hr (.r13, .rel 96) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans (rel (by decide) h.slots.words.2.1)⟩
      rbx := (hr (.rbx, .rel 1256) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans ((rel (by decide) h.slots.job.buf.ent.lin.record).trans (bv _)) }

end

#guard_axioms expand_site

end ProverAsm.Bus.X64.Table.Prove.Msg
