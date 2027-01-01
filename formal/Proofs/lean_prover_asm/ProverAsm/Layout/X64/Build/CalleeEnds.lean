module

public import ProverAsm.Layout.X64.Build.CalleeStages
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.X64.FinishGrowNamed
public import ProverAsm.Layout.X64.Build.CalleesAlloc
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Reserve

/-!
# The build's callees with their own named ends, from their code (x86-64)

The contracts of `CalleeStages` in the form with the callee's own ends (`SpecE`), proved from the placed code:

- `ReserveE.of_placed`: `do_reserve_and_handle` on the pairs returns grown, or stops at `handle_error` after a
  `malloc` or `realloc` of `finish_grow`'s stage answered `0` (`reserveSub`). `PairsFit` excludes the capacity
  overflows, so `finish_grow`'s error is the allocator's (`fgQ_named`).
- `BlockLanesE.of_placed`: `block_lanes_into` stops only after its `malloc` or a `calloc` answered `0`
  (`blockLanesSub`, `blockLanesInto_named`);
- `SortE.of_placed`: `ipnsort` stops nowhere (`SortS.of_placed` for the stops `False`), so its ends are `False` and
  it meets them (`sortSub`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement.RawVec

public section

variable [Host] {rt : Runtime} {S Sr : Nat}

/-- **`do_reserve_and_handle` on the pairs, its stops named**, from its placed code, `finish_grow`'s and the
allocator's contracts. -/
theorem ReserveE.of_placed {kr kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : ReserveE rt S := by
  intro σ h m ⟨hpre, hfit⟩
  unfold PairsFit at hfit
  have hp' : NativeRustcX64.Placed (ProverX64V3Clmul.Runtime.ReserveCore.code.map (relabel id)) kr := by rwa [map_relabel_id]
  have hB2 : 24 * Reserve.newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat 24 + 8 ≤ 2 ^ 63 := by
    unfold Reserve.newCap
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ 24 = 1))]
    exact hfit
  have hcn : callName id ProverX64V3Clmul.Runtime.ReserveCore.code 24 FinishGrow.fgSym = FinishGrow.fgSym :=
    callName_direct (by rfl)
  have hlf : Kraken.label! FinishGrow.fgSym = Host.addrOf kf := hpf.label (j := 0) rfl
  rw [show Kraken.label! reserveSub.entry = Host.addrOf kr from hp.label (j := 0) rfl]
  refine (eventually_reaches (Reserve.entry_walkRN (C := Conf.all) (gs := []) (Sf := Sr + 80) hp' .all (by omega)
    (by decide) (by decide) hpre)).bind fun st1 ⟨h1, hr1⟩ ↦ ?_
  rcases h1 with ⟨hov, -⟩ | ⟨hpc, ⟨⟨hfq, -⟩, hrdi, hrcx⟩, kont⟩
  · exfalso
    have := Nat.le_max_left ((reg m .rsi).toNat + (reg m .rdx).toNat)
      (max (2 * h.cap.toNat) 4)
    omega
  rw [hcn] at hpc
  rcases st1 with ⟨d1, p1⟩
  dsimp only at hpc
  subst hpc
  -- `finish_grow`, its error named
  refine (eventually_reaches (FinishGrow.fgQ_named hpf hmal hre (S := Sr + 80) (Nat.le_refl _) (Nat.dvd_refl 8) σ
    d1 hfq)).bind fun st2 ⟨⟨hpc2, hrsp2, hq2, hn2⟩, hr2⟩ ↦ ?_
  rcases st2 with ⟨d2, p2⟩
  dsimp only at hpc2
  subst hpc2
  obtain ⟨g', hA⟩ := kont ⟨d2, retOf d1⟩ ⟨rfl, hrsp2, hq2⟩
  obtain ⟨-, hle, -⟩ := hA.p
  refine (eventually_reaches (Reserve.post_tag_stepR (C := Conf.all) (gs := []) (Q := fun _ ↦ True) hp' .all rfl
    hpre (by omega) (by decide) hA trivial)).mono fun st3 ⟨h3, hr3⟩ ↦ ?_
  rcases h3 with ⟨h31, h32, h33⟩ | ⟨he, h21, hrdi3⟩
  · exact .inl ⟨h31, h32, Reserve.grown_mono (fun _ hc ↦ hc.1) h33⟩
  -- `finish_grow`'s error: the tag `1` at `out`, the frame's word 8
  have hw : word d2.dmem (reg d1 .rdi) = 1#64 := by
    rw [hrdi, ← h21]
    apply FinishGrow.word_of_bytes
    intro t ht
    have hb := hA.m.known ⟨0, 8, 8, .var 21⟩ (by decide +kernel) t ht
    dsimp only at hb
    rw [Env.base_eq (env := Reserve.post.envAt kr g' d2) (b := rspOf m - BitVec.ofNat 64 48) (n := 56)
      (by rw [show (Reserve.post.envAt kr g' d2).regions = Reserve.frameR m from
        Reserve.cut_regionsR (c := Reserve.post) rfl hA.fixed]; rfl), ← addr_add] at hb
    exact hb
  have hval : FinishGrow.nbOf 24 d1 + (reg d1 .r8).toNat ≤ 2 ^ 63 := by
    unfold FinishGrow.nbOf
    rw [hfq.2.2.1.2]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hrcx) _) hB2
  obtain ⟨s, hs, ha⟩ := hn2 hw hval VecExit
  rw [← hlf] at ha
  refine .inr ⟨kf, hpf, .lib hs ?_ ((ha.pre hr1).trans hr3)⟩
  rw [fgStage_exit hs]
  exact ⟨he, hrdi3 (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _) hB2)⟩

/-- **`block_lanes_into`, its stops named**, from the placed code of the function, its `lanes` closure and
`linear`, and the runtime's `malloc`, `calloc` and `free`: a stop is its `malloc` or a `calloc` answering `0`. -/
theorem BlockLanesE.of_placed {k kL kLin : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (hms : MallocSpec rt Sr) (hcs : CallocSpec rt Sr) (hfs : FreeSpec rt Sr)
    (hS : Sr + 1400 ≤ S) (hl : ProverAsm.Statement.Keccak.linearStack ≤ Sr) (hc : 744 ≤ Sr) :
    BlockLanesE rt S := fun σ depth m hm ↦
  (ProverAsm.Witness.X64.BlockLanes.Into.blockLanesInto_named hp hpL hms hcs hfs
    (ProverAsm.Witness.X64.Linear.linear_spec hpLin) hS hl hc σ depth m hm).mono fun _ h ↦
      h.imp_right fun ⟨hf, e, ha⟩ ↦ ⟨e, ha.elim (fun ha ↦ .lib List.mem_cons_self hf ha)
        fun ha ↦ .lib (List.mem_cons_of_mem _ List.mem_cons_self) hf ha⟩

/-- **`ipnsort` on the pairs has no stop**, from the placed code of the sorts: its ends are `False`. -/
theorem SortE.of_placed (hp : ProverAsm.Bus.X64.Sort.IpnP.SortPlaced) (hS : 13696 ≤ S) : SortE rt S :=
  fun σ xs m hm ↦ SortS.of_placed (Stp := fun _ ↦ False) hp hS σ xs m hm

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.ReserveE.of_placed
#guard_axioms ProverAsm.Layout.X64.Build.SortE.of_placed
#guard_axioms ProverAsm.Layout.X64.Build.BlockLanesE.of_placed
