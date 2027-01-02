module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Ran
public import ProverAsm.Bus.X64.Table.Prove.DispStep
public import ProverAsm.Bus.X64.Table.Prove.Disp.Sites
import ProverAsm.Bus.X64.Table.Prove.Disp.FoldOk
import ProverAsm.Bus.X64.Table.Jobs.FoldClaims
import ProverAsm.Bus.X64.Table.Jobs.EvalsClaims
import ProverAsm.Bus.X64.Table.Jobs.Share
import ProverAsm.Bus.X64.Table.Jobs.Each
import ProverAsm.Bus.X64.Table.Prove.Evals.Serial
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Heavy

/-!
# The fold of a large table: the dispatch

- `fold_to`: the fold's job at the site `foldSite`, from the walks of its claims.
- `fold_site`: from 4224 to 4346, by the pool.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Runtime.X64.DispSite ProverAsm.Bus.X64.Table.Prove.Disp
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The stack that a claim of the fold needs. -/
def foldStack [Host] (c : TCall) : Nat := foldFrame + c.rt.budget

end

public section
variable [Host] {c : TCall} {k r i Sd : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {s : MachineData}

/-- No stop: the fold's claims call nothing that can be refused. -/
theorem no_stop {st : MachineState} (h : ClaimNull [] st) : False := by
  obtain ⟨s, hs, -⟩ := h
  exact List.not_mem_nil hs

/-- The bytes that the job writes are bytes of held blocks. -/
theorem wr_held (he : Entry c) (H : HomeC c) (h : Slotted c r i X v q σ' lines P d rk sp bytes pv s) {x : BitVec 64} (hx : FoldWr (jobF c r i X v q P d rk) x) :
    ∃ b ∈ slotsOf c q :: (P.blocks c.a.n ++ pv.block 1), InRange b.1 b.2 x := by
  rcases hx with hx | hx
  · refine ⟨_, .tail _ (fold_held he H h).1, (state_part (a := 0) (n := 2 * quarterOf c r i d) he H h (by omega) ?_).1⟩
    rw [Nat.mul_zero, show off v.1 0 = v.1 from BitVec.add_zero _]
    exact hx
  · exact ⟨_, .head _, hx⟩

section
variable (he : Entry c) (H : HomeC c) (h : Armed c r i X v q σ' lines P d rk sp bytes pv s)
include he H h

/-- **The state at the site.** -/
theorem fold_pt (hT : 2 ≤ c.T) (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) :
    Pt foldSite c.rt (LocalArea.bytes + (Sd + drainFrame + 8)) σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) s)) (gf c.m0 0) Sd lines σ' s :=
  h.st.st.kept.pt H (Entry.siteHome he (v := (tableFoldVtableLabel, _)) (.tail _ (.head _))) hT hS rfl rfl (taskStep_clr h.some)

omit he in
/-- The workers' numbers do not wrap. -/
theorem num_wraps (w : Nat) (hw : w < c.T) : NoWrap (c.sc.tbs w + addrOf workerIdDtpoffLabel) 8 := by
  have hk := h.st.st.kept
  rcases Nat.eq_zero_or_pos w with rfl | h0
  · have h1 := hk.ready.1.2.2.2.2.1
    have h2 := hk.ready.1.2.2.2.2.2.1
    exact h1 ▸ h2
  · exact (H.start (by omega)).2.1.2 w h0 hw

/-- What a claim writes. -/
theorem claim_wr {cl : Claim} {x : BitVec 64} (hc : ClaimOf c.T (tasksN c r) cl) (hx : (jobF c r i X v q P d rk).W cl x) : FoldWr (jobF c r i X v q P d rk) x := by
  have S := h.st.st
  rcases hx with hx | ⟨t, ht, u, hu, hx⟩
  · have hw1 := (own_live S.kept (.head _)).2.1
    have hw := hc.2.2
    unfold NoWrap at hw1
    exact .inr (inRange_sub (o := 896 * cl.worker) (by show _ ≤ 896 * c.T; omega) (by simp only [slotBytes] at hw1; show 896 * c.T ≤ _; omega) hx)
  · have hu2 : u < 2 * quarterOf c r i d := pairVecs_lt hu
    have hx : InRange (off v.1 (192 * u)) (192 * 1) x := hx
    obtain ⟨-, p2, p3⟩ := state_part he H S (a := u) (n := 1) (by omega) hx
    have z := (S.at_.sizes he H).2.2.2.2
    exact .inl ((inRange_iff (by show v.1.toNat + 192 * (2 * quarterOf c r i d) ≤ _; omega)).mpr (by show v.1.toNat ≤ _ ∧ _ < v.1.toNat + 192 * (2 * quarterOf c r i d); omega))

/-- **The job at the site.** -/
theorem fold_to {ke : Nat} (hp : Placed ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code ke) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hSd : foldStack c ≤ Sd)
    (hhu : HoleUnmapped c.m0.dmem) (hT : 2 ≤ c.T) (hS : Sd + drainFrame + 8 + depth c.m0 ≤ c.S) :
    JobTo foldSite c.rt (LocalArea.bytes + (Sd + drainFrame + 8)) σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } (topOf c.m0 (clr (itOf c) s)) (gf c.m0 0) Sd lines σ'
      ⟨gf c.m0 688, addrOf foldSite.vt, tasksN c r, Host.addrOf (ke + 0)⟩ (FoldBytes (jobF c r i X v q P d rk)) (fun _ ↦ InRegions (jobF c r i X v q P d rk).objs) (jobF c r i X v q P d rk).W
      (fun _ dm _ _ ↦ FoldEnds c r (jobF c r i X v q P d rk) dm) (FoldWr (jobF c r i X v q P d rk)) (ClaimNull []) s := by
  have S := h.st.st
  have hk := S.kept
  have V := Entry.siteHome he (v := (tableFoldVtableLabel, _)) (.tail _ (.head _))
  have hpl := fold_places he H h hS
  have hin := fold_in he H h.st h.env
  have hVt := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := S.at_.sizes he H
  have hn : tasksN c r < 2 ^ 62 := by
    have h1 : blocksOf c r ≤ quarterOf c r i d := Nat.le_mul_of_pos_right _ z3
    have h2 : tasksN c r ≤ blocksOf c r + foldBlocks - 1 := Nat.div_le_self _ _
    have h3 : foldBlocks = 32 := rfl
    omega
  have hwJ : ∀ {x}, FoldWr (jobF c r i X v q P d rk) x → FoldBytes (jobF c r i X v q P d rk) x := fun {x} hx ↦ hx.elim (fun hx ↦ .inr (.inl (Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide)))))) fun hx ↦ .inr (.inr hx)
  refine
    { data := gf_add c.m0 0 688 ▸ (by rw [Nat.zero_add])
      vtable := rfl
      entry := ?_
      tasks := ?_
      small := hn
      byte := fun x hx ↦ (fold_byte he H h hS hx).1
      reads := fun _ x _ hx ↦ .inl (.inl hx)
      writes := fun cl x hc hx ↦ ⟨hwJ (claim_wr he H h hc hx), claim_wr he H h hc hx⟩
      wr := fun x hx ↦ ?_
      run := fun {o m slot out J₀ I} hA hm hmap hJ ↦ ?_ }
  · have hl : Kraken.label! _ = Host.addrOf (ke + 0) := hp.label (j := 0) rfl
    have := RoAt.vtablesAt (vs := tableVtables ++ fillEqVtables) H hk (he.ro.sub fun r hr ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hr))) hVt (tableFoldVtableLabel, _) (List.mem_append_left _ (.tail _ (.head _)))
    rw [← hl]
    exact this
  · show tasksN c r = (reg s .r13).toNat
    rw [show reg s .r13 = BitVec.ofNat 64 (tasksN c r) from S.r13, ofNat_word (by omega)]
  · obtain ⟨b, hb, hin⟩ := wr_held he H S hx
    obtain ⟨f1, f2⟩ := own_free H hk V hT hS hb hin
    exact ⟨f1, (fold_byte he H h hS (hwJ hx)).1.pool, f2⟩
  · have hin' : (jobF c r i X v q P d rk).In m.dmem := Bind.FoldJob.In.agree hin hpl.noWrap fun x hx ↦ (hm x hx).trans (clr_off (fold_task he H h hx)).symm
    have hE : ProverAsm.Bus.X64.Table.Entered c.rt ke ⟨gf c.m0 688, addrOf foldSite.vt, tasksN c r, Host.addrOf (ke + 0)⟩ (jobF c r i X v q P d rk).data (taskCount (jobF c r i X v q P d rk).blocks foldBlocks) foldFrame Sd c.rt.budget :=
      ⟨rfl, rfl, rfl, by show tasksN c r < 2 ^ 64; omega, hSd, Nat.le_refl _⟩
    let y := jobF c r i X v q P d rk
    refine (ClaimRunSlots.dispatch_each (ids := True) (K := y.K) (R := fun _ ↦ InRegions y.objs) (W := y.W) (Q := y.Q) (N := fun _ ↦ 1) hd hA (fold_each hp hE hin' hpl) (fold_use _ _ _ hin' hpl) hJ (fun x hx ↦ ?hole) fun _ ↦ num_wraps H h).mono fun st hx ↦ hx.imp_right fun ⟨a, b, w, γ, hγ⟩ ↦ ?done
    case hole =>
      rw [← Option.not_isSome, hmap x, ← clr_some h.some, Option.not_isSome]
      exact hk.hole x hx (hhu x hx)
    case done =>
      obtain ⟨cs, gs, ht, -, hsl, hγ⟩ := hγ.out
      obtain ⟨h1, h2⟩ := job_end (sc := { c.sc with lines := lines }) (Wr := FoldWr (jobF c r i X v q P d rk)) (Ends := FoldEnds c r (jobF c r i X v q P d rk)) rfl rfl (there_wp hA.there) hγ (fun _ _ ↦ claim_wr he H h) fun ks hks hcs ↦
        ⟨⟨cs, ht, fun w hw ↦ (hsl w hw).1⟩, fun t htN u hu ↦ by
          obtain ⟨cl, hc, h3⟩ := tiles_task hks (Nat.zero_le _) htN
          obtain ⟨-, bs, hQ⟩ := hcs cl hc
          exact hQ.2 t (ProverAsm.Bus.X64.Table.mem_tasksOf.mpr ⟨h3.1, by omega⟩) u hu⟩
      exact ⟨a, b, w, h1, h2⟩

end

/-- **The dispatch by the pool.** -/
theorem fold_site {ke : Nat} (he : Entry c) (hpc : Placed tableCode k) (hp : Placed ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code ke) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hSd : foldStack c ≤ Sd)
    (hhu : HoleUnmapped c.m0.dmem) (hS : Sd + drainFrame + 3840 + 120 ≤ c.S) :
    Stretch k 4224 (fun m ↦ Armed c r i X v q σ' lines P d rk sp bytes pv m ∧ 2 ≤ c.T) (At k 4346 fun m ↦ ∃ σ1 l1, FoldRan c r i X v q σ1 l1 P d rk sp bytes pv m) := by
  rintro m ⟨h, hT⟩
  have H : HomeC c := he.home (by omega)
  have eB : LocalArea.bytes = 3840 := rfl
  have hdp := H.depth
  have hS' : Sd + drainFrame + 8 + depth c.m0 ≤ c.S := by omega
  have V := Entry.siteHome he (v := (tableFoldVtableLabel, _)) (.tail _ (.head _))
  have hk := h.st.st.kept
  have hb : c.rt.budget ≤ Sd + drainFrame := by unfold foldStack at hSd; omega
  refine (site_to foldSite_ok hpc (fold_pt he H h hT hS') (s := ⟨m, _⟩) rfl (hk.rsp.trans H.gf0.symm) hk.df hb (claimNull_ok fun s hs ↦ absurd hs List.not_mem_nil) (fold_to he H h hp hd hSd hhu hT hS')).mono fun st hst ↦ hst.elim (fun hx ↦ (no_stop hx).elim) ?_
  rintro ⟨σ1, l1, E⟩
  obtain ⟨k1, i1, A⟩ := disp_keep H hk h.some V foldSite_ok hT hS' rfl (.head _) E fun x hx ↦ wr_held he H h.st.st hx
  have hr := fun p hp ↦ E.regs p hp
  obtain ⟨_, dm, hend, -, -, hJ, -, -⟩ := E.ends
  refine .inl ⟨E.pc, σ1, l1, ran_of he H h i1 k1 A ?_ (hr (.r12, .sav 1312) (.tail _ (.tail _ (.head _)))) (hr (.r14, .kept) (.tail _ (.head _))) (hr (.r15, .via .r12) (.tail _ (.tail _ (.tail _ (.head _)))))⟩
  have hj : ∀ {x}, FoldBytes (jobF c r i X v q P d rk) x → (clr (itOf c) st.data).dmem.get? x = dm.get? x := fun hx ↦ (clr_off (fold_task he H h hx)).trans (hJ _ hx)
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := h.st.st.at_.sizes he H
  refine ⟨hend.1.imp fun cs hc ↦ ⟨hc.1, fun w hw ↦ ?_⟩, fun t ht u hu ↦ x8At_agree (hend.2 t ht u hu) fun x hx ↦ hj (.inr (.inl ?_))⟩
  · refine (fold_use _ _ _ (fold_in he H h.st h.env) (fold_places he H h hS')).keep w _ _ _ (hc.2 w hw) fun x hx ↦ ?_
    rcases hx with hx | ⟨b, hb, -⟩
    · exact hj ((fold_places he H h hS').slot w hw x hx).1
    · exact absurd hb List.not_mem_nil
  · have hu2 : u < 2 * quarterOf c r i d := pairVecs_lt hu
    exact inRange_sub (o := 192 * u) (by show _ ≤ 192 * (4 * quarterOf c r i d); omega) (by show 192 * (4 * quarterOf c r i d) ≤ _; omega) hx

end

#guard_axioms fold_site

end ProverAsm.Bus.X64.Table.Prove.Bind
