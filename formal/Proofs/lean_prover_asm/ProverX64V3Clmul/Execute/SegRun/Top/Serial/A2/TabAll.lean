module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.TabCell
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the arguments of iteration `k` against memory

- `scan_walk`: the whole scan of the table, by induction on the full buckets left;
- `fr_walk`: the table's drop (1436 to 1451);
- `allEq_iff`: every bucket is memory's cell just when the model's `argsHold` holds;
- `args_walk`: from 1363 to 1451 with `argsHold`, or to 1545 without it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Cell WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg memCell predArgs argsHold foldHash)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs walkFrame)
open ProverX64V3Clmul.Execute.SegRun (seedMap)
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpec argsFrame)

public section

variable [Host] {X : Px a2Fx} {nb : List Region} {g : Nat → BitVec 64} {st : MachineState} {mm : Mem GPow} {hd : MemHdrs}
  {ctrl : BitVec 64} {T : RawTable Nat Cell} {R : MachineState → Prop}

/-! ## The scan -/

/-- **The whole scan** from its head. -/
theorem scan_walk (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (M : MemL X mm hd)
    (kP : ¬ AllEq mm T → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st')
    (kE : AllEq mm T → ∀ g' st', X.At fr nb (TQ mm hd ctrl T nb fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (N v G j0 : Nat) (g : Nat → BitVec 64) (st : MachineState), T.fullList.length ≤ v + N →
      X.At hl nb (TQ mm hd ctrl T nb (HeadQ mm ctrl T G j0 v)) g st → Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro v G j0 g st hN hA
    refine hl_step hX hA kE (fun _ _ _ h ↦ ?_) fun _ _ h ↦ ?_
    · obtain ⟨-, -, -, -, -, -, B, -⟩ := h.p
      exact absurd B.lt (by omega)
    · obtain ⟨-, -, -, -, -, -, hv, -⟩ := h.p
      omega
  | succ N ih =>
    intro v G j0 g st hN hA
    have kS : ∀ G j1 g' st', X.At hl nb (TQ mm hd ctrl T nb (HeadQ mm ctrl T G j1 (v + 1))) g' st' →
        Eventually (step1 Host.exe) R st' := fun G j1 g' st' h ↦ ih (v + 1) G j1 g' st' (by omega) h
    have kB : ∀ G i j0 g' st', X.At hk nb (TQ mm hd ctrl T nb (BucketQ mm ctrl T G j0 v i)) g' st' →
        Eventually (step1 Host.exe) R st' := fun G i j0 g' st' h ↦
      hk_step hX hfree M h kP (kS G) fun g2 st2 h2 ↦ hp_step hX hfree M h2 kP (kS G)
    exact hl_step hX hA kE (fun i g' st' h ↦ kB G i j0 g' st' h) fun g' st' h ↦
      groups_walk hX kB (T.mask + 1) G j0 g' st' (by omega) h

/-! ## The drop -/

omit [Host] in
/-- `ok_Fr` with the return address `1450`, and the call's RDI. -/
theorem ok_Fr_1450 : callOk2 [] [] [] (fr.withRet 1450) fr1 13 wFr.S2 [(0, 0, 2400)] [] [] = true ∧
    ((fr.withRet 1450).dirty ++ [(0, 0, 2400)] ++ []).all (covered [] (exOf [] []) (fr.withRet 1450) fr1) = true ∧
    wFr.S2.reg .rsp = some (.ptr 0 0) ∧ wFr.S2.reg .rdi = some blkS := by
  decide +kernel

omit [Host] in
theorem free_Fr : stFree none fr.S = true := by
  decide +kernel

/-- **The table dropped** (1436 to 1451). -/
theorem fr_walk (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame))
    (hA : X.At fr nb (TQ mm hd ctrl T nb fun _ ↦ True) g st)
    (kE : ∀ g' st', X.At fe [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, ⟨σ, hS⟩, hD, ⟨h253, h254, -⟩, -⟩ := hA.p
  by_cases h0 : T.mask = 0
  · -- hashbrown's static table
    obtain ⟨-, -, rfl⟩ := hD.blk.resolve_right fun h ↦ by have := h.1; omega
    have h254' : g 254 = 0 := h254.trans (by rw [h0]; rfl)
    have e : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 254) (.var 254)) (.lit 0)).eval (fr.envAt X.c.k g st.data) =
        true := by
      refine (ProverX64V3Clmul.Execute.Ends.cT_eval _ (.var 254)).trans (decide_eq_true ?_)
      exact h254'
    refine At2.walkC hX.placed hA free_Fr wFr ⟨fun _ ↦ trivial, fun _ ↦ trivial,
      fun hc ↦ absurd (hc.2.1.symm.trans e) (by decide), trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ absurd (hc.2.1.symm.trans e) (by decide),
        fun st' ⟨_, hc, _⟩ ↦ absurd (hc.2.1.symm.trans e) (by decide), trivial⟩
    exact kE _ st' (Px.next0 (B := fe) (ws0 := []) (bd := []) hX hA rfl rfl rfl rfl rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc free_nil ok_Fr.1 ok_Fr.2.1 (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) fun _ _ _ _ ↦ trivial)
  · -- the block freed
    have hA' := At2.withRet hA free_Fr 1450
    obtain ⟨-, rfl⟩ := hD.nb_eq h0
    have hlt : T.mask < 2 ^ 64 := by have := hD.size h0 hS; omega
    have noA := noblk_a (E := (fr.withRet 1450).envAt X.c.k g st.data) h0 hlt h254
    have noB := hD.noblk_b (E := (fr.withRet 1450).envAt X.c.k g st.data) h0 hS h254
    refine At2.walkRetB hX.placed hA free_Fr wFr 1450 ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
      ⟨fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 noA, fun st' ⟨_, hc, _⟩ ↦ absurd hc.1 noB, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    refine (Px.free (B := fr1) (xb' := []) (Q' := fun _ _ ↦ True) (b := tabBlk 40 ctrl T.mask) hX hfree hA' rfl rfl rfl
      (bd := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil) hm ok_Fr_1450.2.2.1 hpc free_nil ok_Fr_1450.1 ok_Fr_1450.2.1
      (by decide) List.mem_cons_self ((hm.regs _ _ ok_Fr_1450.2.2.2).trans (hD.blk_eval h0 hS h253 h254)) List.nodup_nil
      (fun x ↦ by simp) fun _ _ _ _ ↦ trivial).bind fun st2 h2 ↦ ?_
    refine At2.walkB hX.placed h2 wFr1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact kE _ st' (Px.next0 (B := fe) (ws0 := []) (bd := []) hX h2 rfl rfl rfl rfl rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc free_nil ok_Fr1.1 ok_Fr1.2 (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) fun _ _ _ _ ↦ trivial)

/-! ## The model -/

omit [Host] in
/-- **The scan's check is `argsHold`**: a cell past `used` is unwritten (`Mem.Clean`). -/
theorem allEq_iff {x : WalkState GPow} {p : Prediction Arg} {k : Nat} (hcl : x.1.Clean)
    (hnd : (p.args.map (·.1)).Nodup) (hrep : T.Rep foldHash (seedMap (predArgs p k))) :
    AllEq x.1 T ↔ argsHold x p k = true := by
  have hk : ((predArgs p k).map Prod.fst).Nodup := by
    have e : (predArgs p k).map Prod.fst = (p.args.map (·.1)).map ((p.start k).fp + ·) := by
      simp [predArgs, Function.comp_def]
    rw [e]
    exact hnd.map fun _ _ h ↦ Nat.add_left_cancel h
  have hmc : ∀ c, memCell x.1 c = x.1.cells c := fun c ↦ by
    rcases Nat.lt_or_ge c x.1.used with h | h
    · exact Merge.memCell_lt h
    · rw [Merge.memCell_ge h, hcl c h]
  unfold AllEq argsHold
  rw [List.all_eq_true]
  constructor
  · intro h a ha
    obtain ⟨n, -, j, -, hf, hkey, -⟩ := hrep.reach a.1 a.2 (Merge.seedMap_mem hk ha)
    have hi : (T.probeAt (foldHash a.1) n + j) &&& T.mask ≤ T.mask := Nat.and_le_right
    have h1 := h _ hi hf
    have h2 := hrep.full _ hi hf
    rw [hkey, Merge.seedMap_mem hk ha] at h2
    rw [hkey, hmc] at h1
    rw [beq_iff_eq, h1]
    exact (Option.some.inj h2).symm
  · intro h i hi hf
    obtain ⟨a, ha, e1, e2⟩ := Merge.of_seedMap (hrep.full i hi hf)
    have h1 := h a ha
    rw [beq_iff_eq] at h1
    rw [hmc, ← e1, h1, e2]

/-! ## All of it -/

/-- **The arguments of iteration `k`** (1363): to 1451 when memory holds them, else to 1545; or the call stops. -/
theorem args_walk (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame))
    (hargs : Args.ArgsSpec X.c.rt (X.c.S + walkFrame - argsFrame)) {hc hd' ha : VecHdr} {p : Prediction Arg} {k : Nat}
    {x : WalkState GPow} (P : PredL X hc hd' ha p) (M : MemL X x.1 hd) (hcl : x.1.Clean)
    (hk : X.g0 220 = BitVec.ofNat 64 k) (hk2 : 2 ≤ k) (hk64 : k < 2 ^ 64) (hnd : (p.args.map (·.1)).Nodup)
    (hfit : ∀ a ∈ p.args, (p.start k).fp + a.1 < 2 ^ 32) (hA : X.At f2 [] (fun _ _ ↦ True) g st)
    (hcu : min p.at2.cursors.length p.dcur.length < 2 ^ 60) (hR : ∀ st', ProverX64V3Clmul.Runtime.AllocAbort st' → R st')
    (kP : argsHold x p k = false → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st')
    (kE : argsHold x p k = true → ∀ g' st', X.At fe [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  f2_call hX hargs P hk hk2 hk64 hnd hfit hA hcu hR fun _ _ _ h1 ↦ ta0_walk hX h1 fun _ _ h2 ↦
    ta_walk hX M h2 fun _ T hrep g3 st3 h3 ↦ scan_walk hX hfree M
      (fun hn ↦ kP (Bool.eq_false_iff.mpr fun h ↦ hn ((allEq_iff hcl hnd hrep).mpr h)))
      (fun he _ _ h4 ↦ fr_walk hX hfree h4 (kE ((allEq_iff hcl hnd hrep).mp he))) T.fullList.length 0 0 0 g3 st3 (by
          omega) h3

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
