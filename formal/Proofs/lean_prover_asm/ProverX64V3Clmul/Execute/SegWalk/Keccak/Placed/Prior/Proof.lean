module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Head
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Store
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Tail
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: `PriorSpec` (K9)

From `.LBB520_1308` (7823, `AtCells`): RBX the prior words' block, R14 `0` (`wSt0`, `n = 0` dead:
`n ≥ 2`), the loop of `n` iterations (`head_obs`, `obs_next`), `place_value` (`pv_run`): at 7929
`AtPlaced`, or a stop entry in `over`, `grow_one<Event>` or `place_value`. The page-index panics
(7850, 7875) are dead (`Side.ownPaged`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF ExOk gE gE_gh StartShape)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {cc : Fin 8} {base : Nat} {wr : List Nat × UInt64} {s : SegMem GPow}
  {cp pp : BitVec 64}

/-- **To the loop** (7823 to 7839): from `AtCells`'s state, `LoopAt 0`. -/
theorem st0_run (hp : KOn ρ k c la)
    (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)) (hrm : SegWalk.Room ρ s 4 1) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    {hk' : VecHdr} {m : MachineData}
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' (cpBlocks cc cp pp) m)
    (W : Words c lanes cc base wr cp pp [] m.dmem) (hrbp : (reg m .rbp).toNat = placedCells cc) :
    Eventually ρ.tr
      (fun st ↦ st.pc = Host.addrOf (k + 7839) ∧ LoopAt c la hk ks lanes cc base wr s cp pp 0 st.data)
      ⟨m, Host.addrOf (k + 7823)⟩ := by
  set n := placedCells cc with hn
  have hn2 := (placedCells_le cc).1
  have hn3 := n_le cc
  set Z := XP c σ1 h1 s tb1 m 0 [(60, pp), (62, BitVec.ofNat 64 n)] with hZ
  have HF : HFrame Z.d := M.hframe
  have hex : ExOk Z := exOk_of (by show ([60, 62] : List Nat).Nodup; decide)
    (fun p hp ↦ by
      simp only [Z, XP, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl)
  have hg0 : Gh Z (gE Z) := gE_gh HF hex
  have e60 : gE Z 60 = pp :=
    gE_ex HF hex (List.mem_of_getElem? (i := 0) rfl)
  have e62 : gE Z 62 = BitVec.ofNat 64 n :=
    gE_ex HF hex (List.mem_of_getElem? (i := 1) rfl)
  have hrbpE : reg m .rbp = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by
    rw [hrbp, toNat_small (by omega)])
  have hA := PutKit.start_at (k := k) (fr := fr) HF hex (A := st0) (regs := [(.rbp, 62)])
    (fws := [(144, 60)]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      show reg m .rbp = gE Z 62
      rw [e62]; exact hrbpE)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      show WordAt m.dmem (c.R + BitVec.ofNat 64 144) 8 (gE Z 60).toNat
      rw [e60]; exact W.hdrs.priorP)
    M.segW M.df
  obtain ⟨hrbx1, hr141, hrbp1, hrsp1, hr151, hww⟩ := ok_st0
  obtain ⟨b0', -⟩ := PutKit.base_rs (k := k) (B := st0) (rest := []) (by rfl) (g := gE Z) (d := m)
  have b0 : (st0.envAt k (gE Z) m).base 0 = c.R - 8#64 := b0'.trans hg0.base
  have hU : Under ρ k Z.d := M.under hp hR (hrm.mono (by decide) le_rfl)
  refine hU.walk hA (PutKit.cut_rs (X := Z) hU.ok hU.hin (by rfl) hg0.base hg0.sa _) ok_st0_conds ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- `n = 0`: dead.
    exfalso
    have h := hcd.1
    revert h
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (gE Z 62) (gE Z 62)) (BitVec.ofNat 64 0) =
      true → False
    rw [e62, Arith.Put.eq64_eval]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, decide_eq_true_eq]
    rw [ofNat_eq_iff (lt64 (by omega)) (lt64 (by omega))]
    omega
  · have hk1 : Kept m.dmem st'.data.dmem := hm.kept_ro hA.wf
    have heq : ∀ p, st'.data.dmem.get? p = m.dmem.get? p := fun p ↦
      hm.sameOutside_within hA.wf hww p fun ⟨_, h, _⟩ ↦ by cases h
    have hrsp : rspOf st'.data = c.R := by
      show st'.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hrsp1]
      show (st0.envAt k (gE Z) m).base 0 + BitVec.ofInt 64 8 = _
      rw [b0]; exact BitVec.sub_add_cancel _ _
    have hr15 : reg st'.data .r15 = reg m .r15 :=
      (hm.regs .r15 _ hr151).trans ((PutKit.gE_fixed (X := Z)).regs .r15)
    have M' := M.of_writes hk1 (X := fun _ ↦ False) (fun p _ ↦ heq p) (fun _ h ↦ h.elim) hrsp
      (hm.df.trans M.df) hr15 (M.segW.of_agree fun i _ ↦ heq _)
    refine .done _ ⟨hpc, ⟨σ1, h1, tb1, hk', M'⟩, W.of_agree fun p _ ↦ heq p, ?_, ?_, ?_⟩
    · exact (hm.regs .rbp _ hrbp1).trans e62
    · refine (hm.regs .rbx _ hrbx1).trans ?_
      show gE Z 60 = _
      rw [e60, show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]
    · exact (hm.regs .r14 _ hr141).trans rfl

/-- **The loop**: from the head before iteration `j`, `j + d + 1 = n`, at 7917 `LoopAt n`, or a
stop entry. -/
theorem loop_run (hp : KOn ρ k c la)
    (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)) (hrm : SegWalk.Room ρ s 4 1) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym
      32 8 c.rt c.S)
    (sd : Side c) (hmax : base + placedCells cc ≤ maxCells) :
    ∀ (d j : Nat) (m : MachineData), j + d + 1 = placedCells cc →
      LoopAt c la hk ks lanes cc base wr s cp pp j m →
      Eventually ρ.tr
        (fun st ↦ (st.pc = Host.addrOf (k + 7917) ∧
            LoopAt c la hk ks lanes cc base wr s cp pp (placedCells cc) st.data) ∨ ρ.Stp st)
        ⟨m, Host.addrOf (k + 7839)⟩ := by
  intro d
  induction d with
  | zero =>
    intro j m hjd LA
    refine (head_obs hp hR hrm hO hG sd hmax (by omega) LA).bindR fun st h ↦ ?_
    rcases h with ⟨hpc, OA⟩ | h
    · obtain ⟨dt, pc⟩ := st
      simp only at hpc
      subst hpc
      refine (obs_next hp hR hrm (by omega) OA).monoR fun st ⟨hc, LA'⟩ ↦ ?_
      rcases hc with ⟨-, h⟩ | ⟨hpc', h⟩
      · omega
      · exact .inl ⟨hpc', h ▸ LA'⟩
    · exact .done _ (.inr h)
  | succ d ih =>
    intro j m hjd LA
    refine (head_obs hp hR hrm hO hG sd hmax (by omega) LA).bindR fun st h ↦ ?_
    rcases h with ⟨hpc, OA⟩ | h
    · obtain ⟨dt, pc⟩ := st
      simp only at hpc
      subst hpc
      refine (obs_next hp hR hrm (by omega) OA).bindR fun st ⟨hc, LA'⟩ ↦ ?_
      rcases hc with ⟨hpc', -⟩ | ⟨-, h⟩
      · obtain ⟨dt', pc'⟩ := st
        simp only at hpc'
        subst hpc'
        exact ih (j + 1) dt' (by omega) LA'
      · omega
    · exact .done _ (.inr h)

/-- **At the call of `place_value`** (7928): the lanes pushed, the rows as at the entry, RSI the two low limbs of the prior words. -/
@[expose] def AtPrior (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) (lanes : KeccakState) (cc : Fin 8) (base : Nat) (s : SegMem GPow) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 7928) ∧ (∃ hk', Loop.LanesStep c.m0.dmem st.data.dmem la hk hk' ks (ks.push lanes)) ∧ (∃ σ g, RowsAt σ st.data.dmem c.R g c.rs) ∧
    LimbsAt st.data.dmem (reg st.data .rsi) (priorOf (getRun (outs cc base) s).1)

/-- **The prior words** (K9, 7823 over the call at 7928 to 7929), from `over`'s, `grow_one<Event>`'s and
`place_value`'s contracts. -/
theorem prior_via (hp : KOn ρ k c la) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S) (hPV : PlaceValueE ρ c.rt c.S) {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : KeccakFlags} {m : MachineData} (P : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) (AC : AtCells c la hk ks lanes cc base wr s m) (hrm : SegWalk.Room ρ s 4 1) :
    Runtime.Via ρ.tr ρ.Stp (AtPrior k c la hk ks lanes cc base s)
      (fun st ↦ (st.pc = Host.addrOf (k + 7929) ∧ AtPlaced c la hk ks lanes cc base wr s st.data) ∨ ρ.Stp st) ⟨m, Host.addrOf (k + 7823)⟩ := by
  obtain ⟨σ1, h1, tb1, hk', cp, pp, M, hdrs, hcells, hrbp, hlanes, h1320, hroom, hmax, hrw⟩ := AC
  have hn2 := (placedCells_le cc).1
  refine (st0_run (s := s) hp P.readsOff hrm M ⟨hdrs, hcells, hlanes, h1320, limbsAt_nil, hrw⟩ hrbp).bindR
    fun st ⟨hpc, LA⟩ ↦ ?_
  obtain ⟨dt, pc⟩ := st
  simp only at hpc
  subst hpc
  refine (loop_run hp P.readsOff hrm hO hG sd hmax (placedCells cc - 1) 0 dt (by omega) LA).bindR fun st h ↦ ?_
  rcases h with ⟨hpc, LA'⟩ | h
  · obtain ⟨dt', pc'⟩ := st
    simp only at hpc
    subst hpc
    have hl : (getRun (outs cc base) s).1 = (getRun ((outs cc base).take (placedCells cc)) s).1 := by rw [take_outs]
    obtain ⟨σ, h, tb, hk2, M2⟩ := LA'.pat
    exact (pv_run hp hPV P hroom hrm hmax LA').mono (fun b ⟨hpcb, hd, hr⟩ ↦ ⟨hpcb, ⟨hk2, by rw [hd]; exact M2.lanes⟩, ⟨σ, _, by rw [hd]; exact M2.rows⟩,
      by rw [hd, hr, hl]; exact LA'.words.prior⟩) fun _ h ↦ h
  · exact .done _ (.inl h)

/-- **The prior words** (K9, 7823 to 7929): `PriorSpec`, from `over`'s, `grow_one<Event>`'s and
`place_value`'s contracts. -/
theorem prior_spec (hp : KOn ρ k c la) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym
      32 8 c.rt c.S)
    (hPV : PlaceValueE ρ c.rt c.S) : PriorSpec ρ k c la hk ks :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ P sd _ AC hrm ↦ (prior_via hp hO hG hPV P sd AC hrm).run fun _ h ↦ .inr h

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.prior_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
