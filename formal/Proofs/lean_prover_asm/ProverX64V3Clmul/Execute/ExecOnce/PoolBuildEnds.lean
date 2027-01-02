module

public import ProverAsm.Contract.Prove.Handoff.BuildInPool
public import ProverX64V3Clmul.Runtime.NamesVisit
import ProverX64V3Clmul.Execute.ExecOnce.CallPlaces
import ProverAsm.Heavy

/-!
# The build of one given execution from 118 to 2656, with its fills and its pool (x86-64)

`r` is one execution, at the build's start (118) at its place `z`.

- `PoolWhole`: on one list of states: 1856, 2009, the call and the return of each of the six fills in their order, and 2656 with the pool. No stop stands in the place of one of them. With no pool at 118 and two threads or more, the call and the return of the setup of `POOL` are on the list too, after 118 and before 2656, and the pool at 2656 is the one that this setup made. **With one thread there is no pool**: no setup runs for it, and the names `pool`, `wp` stand for nothing;
- `PoolWholeBy … z n`: the states of `r` from `z` to `n` are such a list, and `r n` is the state at 2656;
- **`PoolBuildEnds`**: `built`: such a place `n`, with no stop of the build from `z` up to it; or `stopped`: the first stop of the build from `z` on, and no such place at or before it. So a stop that comes later does not take the place of the pool at 2656;
- **`pool_build_ends`**: each execution from a start of the build has one of the two. It is the chain `build_inPool_made_in`, read on the execution itself; no walk is new.

**Not said.**
- At which of its places the setup runs: 230 or 1470 (before 1856), 7042 (before 2009), or in a fill. It is after 118 and before 2656. That no other call of it is there is not said.
- For a pool that is there at 118: which call made it. In `execute_once` two places can set the pool up before 23: `Plan::new` (244 to 262) and the launch of the segments (2006 to 2028); or an earlier call of the process did.
- That a worker keeps running. The states are those of the calling thread. What the other threads do is in the trusted contracts of the setup and of `drain`.
- That `stopped` ends `r`, or that its place is the failure itself. With the ends `PoolOwn` (`OwnEnd`): in the case `own` the place is the setup's entry, from which `r` never returns and comes to a stop; in the case `other` the setup has returned in `r`, another possible run stops there, and `r` can go on to 2656.
- That no earlier state was at the pc of a named one, and what follows 2656.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Layout.X64.Build.S4 (WarmDone ColdDone FillsTo kindOf)
open ProverX64V3Clmul.DispKit (Met PoolInitIn first_unless)
open ProverX64V3Clmul.Runtime (holeRt)
open scoped List

@[expose] public section

/-- **`c` is the build's call of table `t`'s fill**, which returns to 2113. -/
def FillCallAt [Host] (k t : Nat) (c : MachineState) : Prop := ∃ v, (v, kindOf t) ∈ tableKinds ∧ c.pc = Kraken.label! v.fill ∧ retOf c.data = Host.addrOf (k + 2113)

/-- **The build from its start `m` at 118, the last of `D`, to its end `e` at 2656, on the list `L`**: 1856, 2009, the call and the return of each of the six fills, and 2656, with no stop in the place of one of them. With a pool at 118: at 2656 one `DispatchRt` from that
pool, its placement kept and `IN_TASK` clear. With one thread the same clause holds for `T = 1`, where there is no pool: `pool` and `wp` name nothing. With no pool and `n ≥ 2` threads: each fill returns with no pool still, with the one that it set up, or with one that was there; at 2656 a pool is ready and
placed, and `IN_TASK` is clear. **And the pool at 2656 is the setup's** (`SetupPoolAt`): the call of the setup of `POOL` and its return, with the pool that it made, are on `L` after `D` and before `e`, and that pool is ready at `e`. -/
def PoolWhole [Host] (rt : Runtime) (S Si k : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (a : BuildArgs) (m : MachineData) (e : MachineState) (L D : List MachineState) : Prop :=
  let cell := tb + addrOf workerIdDtpoffLabel
  let Win := fun d : MachineData ↦ ∃ σw, WindowAt rt S σ σw tb off a m d
  let Ks := fun d d' : MachineData ↦ ProverAsm.Statement.Commit.KsAt d'.dmem (stateBase d) (keccakInputsOf a.blocks (shape a).n).toList
  let Warm := WarmDone (holeRt rt m.dmem) (S - 8) cell tb off (k + 2113) a
  (∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T pool wp cell sc m.dmem ∧ PoolPlacementAt σ T pool wp cell sc m.dmem ∧
    CutsFills (fun _ ↦ False) k Win Ks (FillCallAt k) Warm (fun _ ↦ False)
      (fun _ f _ _ ↦ f = e ∧ ∃ σ' lines, DispatchRt rt σ σ' pool wp cell T sc (onFoot a m).taken lines m f.data ∧ PoolPlacementAt σ' T pool wp cell { sc with lines := lines } f.data.dmem ∧
        ProverAsm.Runtime.WordAt f.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) L D) ∨
  (PoolUninit m.dmem ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem ∧
    CutsFills (fun _ ↦ False) k Win Ks (FillCallAt k) (fun t c q ↦ ColdDone (holeRt rt m.dmem) (S - 8) Si cell tb off (k + 2113) a t n c q ∨ Warm t c q) (fun _ ↦ False)
      (fun _ f L _ ↦ f = e ∧ PoolUpAt2656 tb off f.data ∧ SetupPoolAt (holeRt rt m.dmem) Si n tb off L D f) L D)

/-- **From its place `z` at 118 the execution `r` has gone through the whole build, and is at 2656 at the place `n`.** -/
def PoolWholeBy [Host] (r : Nat → MachineState) (rt : Runtime) (S Si k : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (a : BuildArgs) (m : MachineData) (z n : Nat) : Prop :=
  ∃ d, n = z + d ∧ Met (fun i ↦ r (z + i)) (fun L ↦ PoolWhole rt S Si k σ tb off a m (r n) L [⟨m, Host.addrOf (k + 118)⟩]) d

/-- **What the execution `r` comes to from the build's start `m` at its place `z`.** `Ep`: the ends of `POOL`'s setup. -/
inductive PoolBuildEnds [Host] (Ep : MachineState → Prop) (r : Nat → MachineState) (rt : Runtime) (S Si k : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (a : BuildArgs) (m : MachineData) (z : Nat) : Prop
  /-- The whole build to 2656 at `n`, with no stop of the build from `z` up to it. -/
  | built {n : Nat} (whole : PoolWholeBy r rt S Si k σ tb off a m z n) (clean : ∀ j, z ≤ j → j < n → ¬ BuildStopOf Ep rt k tb off m (r j))
  /-- **The first stop of the build from `z` on**; at or before it `r` has not gone through the whole build. -/
  | stopped {n : Nat} (order : z ≤ n) (stop : BuildStopOf Ep rt k tb off m (r n)) (first : ∀ j, z ≤ j → j < n → ¬ BuildStopOf Ep rt k tb off m (r j)) (before : ∀ e, PoolWholeBy r rt S Si k σ tb off a m z e → n < e)

end

public section

section
variable {L D : List MachineState}

private theorem mem_last {α : Type} {L D : List α} {a : α} (h : D ++ [a] <+ L) : a ∈ L := h.subset (List.mem_append_right _ (List.mem_singleton_self a))

/-- **The part of the list up to the last `f`** has each list that ends at an `f`. -/
private theorem last_place {α : Type} {f : α} {L A : List α} (h : A ++ [f] <+ L) : ∃ P, P ++ [f] <+ L ∧ ∀ X, X ++ [f] <+ L → X ++ [f] <+ P ++ [f] := by
  induction L using List.reverseRecOn with
  | nil => exact absurd (List.sublist_nil.1 h) (by simp)
  | append_singleton l b ih =>
    by_cases hb : b = f
    · subst hb
      exact ⟨l, .refl _, fun _ h ↦ h⟩
    have hl : ∀ {X : List α}, X ++ [f] <+ l ++ [b] → X ++ [f] <+ l := fun {X} h ↦ by
      have h := List.reverse_sublist.2 h
      rw [List.reverse_append, List.reverse_append] at h
      change f :: X.reverse <+ b :: l.reverse at h
      refine List.reverse_sublist.1 ?_
      rw [List.reverse_append]
      change f :: X.reverse <+ l.reverse
      cases h
      · assumption
      · exact absurd rfl hb
    obtain ⟨P, h1, h2⟩ := ih (hl h)
    exact ⟨P, h1.trans (List.sublist_append_left _ _), fun X hX ↦ h2 X (hl hX)⟩

variable [Host] {G Stp Q : MachineState → Prop} {Call Call' : Nat → MachineState → Prop} {Done Done' : Nat → MachineState → MachineState → Prop} {K : MachineState → MachineState → List MachineState → List MachineState → Prop} {k : Nat} {w : MachineState}

/-- With no stop on the list, the fills' chain to 2656 needs only the part of the list that ends at 2656. -/
private theorem fillsTo_cut (hG : ∀ q ∈ L, ¬ G q) (hS : ∀ q ∈ L, ¬ Stp q) (hC : ∀ t c, Call t c → Call' t c) (hD : ∀ t c q, Done t c q → Done' t c q) (hK : ∀ w e C, K w e L C → e ∈ L → Q e) :
    ∀ {n t : Nat} {C : List MachineState}, FillsTo L Call Done Stp (EndOn G k K w L) n t C →
      ∃ A f, A ++ [f] <+ L ∧ C <+ A ∧ ∀ L', A ++ [f] <+ L' → FillsTo L' Call' Done' (fun _ ↦ False) (EndOn (fun _ ↦ False) k (fun _ e _ _ ↦ e = f ∧ Q e) w L') n t C
  | 0, _, C, h => by
    obtain ⟨e, h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := h2.resolve_left (hG e (mem_last h1))
    exact ⟨C, e, h1, .refl _, fun L' hL ↦ ⟨e, hL, .inr ⟨h3, rfl, hK _ _ _ h4 (mem_last h1)⟩⟩⟩
  | _ + 1, _, C, h => by
    obtain ⟨c, h1, h2⟩ := h
    obtain ⟨h3, q, h4, h5⟩ := h2.resolve_left (hS c (mem_last h1))
    obtain ⟨h6, h7⟩ := h5.resolve_left (hS q (mem_last h4))
    obtain ⟨A, f, h8, h9, h10⟩ := fillsTo_cut hG hS hC hD hK h7
    have hA : C ++ [c] ++ [q] <+ A ++ [f] := h9.trans (List.sublist_append_left _ _)
    exact ⟨A, f, h8, ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans h9, fun L' hL ↦
      ⟨c, ((List.sublist_append_left _ _).trans hA).trans hL, .inr ⟨hC _ _ h3, q, hA.trans hL, .inr ⟨hD _ _ _ h6, h10 L' hL⟩⟩⟩⟩

/-- The same for the build's chain. -/
private theorem cutsFills_cut {Win : MachineData → Prop} {Ks : MachineData → MachineData → Prop} (h : CutsFills G k Win Ks Call Done Stp K L D) (hG : ∀ q ∈ L, ¬ G q) (hS : ∀ q ∈ L, ¬ Stp q) (hC : ∀ t c, Call t c → Call' t c)
    (hD : ∀ t c q, Done t c q → Done' t c q) (hK : ∀ w e C, K w e L C → e ∈ L → Q e) :
    ∃ A f, A ++ [f] <+ L ∧ ∀ L', A ++ [f] <+ L' → CutsFills (fun _ ↦ False) k Win Ks Call' Done' (fun _ ↦ False) (fun _ e _ _ ↦ e = f ∧ Q e) L' D := by
  obtain ⟨w, h1, h2⟩ := h
  obtain ⟨h3, j, h4, h5⟩ := h2.resolve_left (hG w (mem_last h1))
  obtain ⟨h6, h7⟩ := h5.resolve_left (hG j (mem_last h4))
  obtain ⟨A, f, h8, h9, h10⟩ := fillsTo_cut (w := w) hG hS hC hD hK h7
  have hA : D ++ [w] ++ [j] <+ A ++ [f] := h9.trans (List.sublist_append_left _ _)
  exact ⟨A, f, h8, fun L' hL ↦ ⟨w, ((List.sublist_append_left _ _).trans hA).trans hL, .inr ⟨h3, j, hA.trans hL, .inr ⟨h6, h10 L' hL⟩⟩⟩⟩

end

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
  {M : BitVec 64 → Prop} {Ep Ep' : MachineState → Prop} {L D : List MachineState}

/-- **The chain of the build with no stop on its list is the whole build**, and the part of the list up to 2656 is enough for it. -/
private theorem pool_whole (h : BuildInPoolOf Ep rt S Si k σ M tb off x pi hold a m L D) (hm : ∀ n, 2 ≤ n → PoolUninit m.dmem → TopologyAt n m.dmem → BuildInSetupOf Ep rt S Si k σ M tb off x pi hold a m n L D)
    (hSi : PoolInitSpec rt Si tb off) (hn : ∀ q ∈ L, ¬ BuildStopOf Ep rt k tb off m q) :
    ∃ A f, A ++ [f] <+ L ∧ ∀ L', A ++ [f] <+ L' → PoolWhole rt S Si k σ tb off a m f L' D := by
  rcases h with ⟨T, pool, wp, sc, h1, h2, h0, h3, h⟩ | ⟨hu, ⟨T, h2, ht⟩, -⟩
  · obtain ⟨A, f, h4, h5⟩ := cutsFills_cut (Call' := FillCallAt k) (Done' := WarmDone (holeRt rt m.dmem) (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (k + 2113) a)
      (Q := fun f ↦ ∃ σ' lines, DispatchRt rt σ σ' pool wp (tb + addrOf workerIdDtpoffLabel) T sc (onFoot a m).taken lines m f.data ∧
        PoolPlacementAt σ' T pool wp (tb + addrOf workerIdDtpoffLabel) { sc with lines := lines } f.data.dmem ∧ ProverAsm.Runtime.WordAt f.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0)
      h hn (fun q hq h ↦ hn q hq (.inl ⟨h.failure.1, h.2.2, h.failure.2⟩)) (fun _ _ ⟨v, k1, k2, k3, _⟩ ↦ ⟨v, k1, k2, k3⟩) (fun _ _ _ h ↦ h) fun _ e _ h he ↦ h.2.elim (·.2) fun h ↦ (hn e he (.inl h)).elim
    exact ⟨A, f, h4, fun L' hL ↦ .inl ⟨T, pool, wp, sc, h1, h2, h0.1.2.2.2.2.1, h3, h5 L' hL⟩⟩
  · obtain ⟨A, f, h4, h5⟩ := cutsFills_cut (Call' := FillCallAt k)
      (Done' := fun t c q ↦ ColdDone (holeRt rt m.dmem) (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb off (k + 2113) a t T c q ∨ WarmDone (holeRt rt m.dmem) (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (k + 2113) a t c q)
      (Q := fun f ↦ PoolUpAt2656 tb off f.data ∧ SetupPoolAt (holeRt rt m.dmem) Si T tb off L D f) (hm T h2 hu ht) hn (fun q hq h ↦ hn q hq (h.elim (fun h ↦ .inl ⟨h.failure.1, h.2.2, h.failure.2⟩) fun h ↦ .inr ⟨hu, ⟨T, h2, ht⟩, Si, hSi, h⟩))
      (fun _ _ h ↦ h.elim (fun ⟨v, k1, k2, k3, _⟩ ↦ ⟨v, k1, k2, k3⟩) fun ⟨v, k1, k2, k3, _⟩ ↦ ⟨v, k1, k2, k3⟩) (fun _ _ _ h ↦ h) fun _ _ _ h _ ↦ ⟨h.1.1.pool, h.2⟩
    -- up to the last place of `f` on the list, the setup's two states and the chain's are both there
    obtain ⟨B, h6, h7⟩ := last_place h4
    exact ⟨B, f, h6, fun L' hL ↦ by
      have h := (h5 L' ((h7 A h4).trans hL)).map (K' := fun _ e _ _ ↦ e = f ∧ PoolUpAt2656 tb off e.data ∧ SetupPoolAt (holeRt rt m.dmem) Si T tb off L' D e)
        (fun _ h ↦ h) (fun _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ⟨h8, h9, s, q, r, h10, h11, h12⟩ ↦ by
          subst h8
          exact ⟨rfl, h9, s, q, r, h10, (h7 _ h11).trans hL, h12⟩
      exact .inr ⟨hu, T, h2, ht, h⟩⟩

/-- **Each execution from the build's start at its place `z`**: the whole build to 2656 with no stop before it, or the first stop, with the whole build not done at or before it. `hE`: the setup of `POOL` ends in `Ep'`; `hEp`: at a place of `r` such an end is in `Ep`. -/
theorem pool_build_ends {r : Nat → MachineState} {z : Nat} (hr : ProverX64V3Clmul.DispKit.Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hz : r z = ⟨m, Host.addrOf (k + 118)⟩) (hE : PoolUninit m.dmem → ∀ d, PoolInitIn Ep' (holeRt rt d) Si tb off) (hEp : ∀ i, Ep' (r i) → Ep (r i)) (K : RunCode k)
    (F : ProverAsm.Contract.Prove.Handoff.Entry rt S σ tb off x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb off a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) off M m.dmem) (hS : MemSafe proveImageAll σ M) :
    PoolBuildEnds Ep r rt S Si k σ tb off a m z := by
  obtain ⟨n, hT, L, hN, h⟩ := ((build_inPool_made_in (μ := .each) (b0 := ⟨m, Host.addrOf (k + 118)⟩) (C0 := []) hE K F B hpow R hR hS).each).met_from hr hz (hz ▸ (hr.base z).trans hbase)
  by_cases hs : ∃ j ≤ n, BuildStopOf Ep rt k tb off m (r (z + j))
  · obtain ⟨j, -, hj⟩ := hs
    rcases first_unless (S := fun i ↦ BuildStopOf Ep rt k tb off m (r i)) (A := PoolWholeBy r rt S Si k σ tb off a m z) (Nat.le_add_right z j) hj with ⟨e, h1, h2⟩ | ⟨e, h1, h2, h3, h4⟩
    · exact .built h1 h2
    · exact .stopped h1 h2 h3 h4
  -- each named state is a place of `r`, so none is a stop
  have hno : ∀ q ∈ L, ¬ BuildStopOf Ep' rt k tb off m q := fun q hq h ↦ by
    obtain ⟨j, -, rfl, h2⟩ := ProverX64V3Clmul.DispKit.Names.visits (t := fun i ↦ r (z + i)) (p := 0) (d := n) hN (List.singleton_sublist.2 hq)
    have h2 : j ≤ 0 + n := h2
    exact hs ⟨j, by omega, h.imp_right fun ⟨u, t, Si, hs, σ', T, hq, hw⟩ ↦ ⟨u, t, Si, hs, σ', T, hEp (z + j) hq, hw⟩⟩
  have hM : Met (fun i ↦ r (z + i)) (fun L ↦ (BuildInPoolOf Ep' rt S Si k σ M tb off x pi hold a m L [⟨m, Host.addrOf (k + 118)⟩] ∧
      ∀ n, 2 ≤ n → PoolUninit m.dmem → TopologyAt n m.dmem → BuildInSetupOf Ep' rt S Si k σ M tb off x pi hold a m n L [⟨m, Host.addrOf (k + 118)⟩]) ∧ ∀ q ∈ L, ¬ BuildStopOf Ep' rt k tb off m q) n := ⟨hT, L, hN, h, hno⟩
  obtain ⟨d, hd, h⟩ := hM.cut (P' := fun f L ↦ PoolWhole rt S Si k σ tb off a m f L [⟨m, Host.addrOf (k + 118)⟩]) fun _ ⟨⟨h, hm⟩, hn⟩ ↦ pool_whole h hm B.pool hn
  exact .built (n := z + d) ⟨d, rfl, h⟩ fun j h1 h2 h3 ↦ hs ⟨j - z, by omega, by rwa [Nat.add_sub_cancel' h1]⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_build_ends
