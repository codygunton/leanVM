module

public import ProverAsm.Runtime.X64.PoolInit.TurnStd
public import ProverAsm.Runtime.X64.PoolInit.TurnVec

/-!
# One stretch of a turn (x86-64)

`turn_walk`: from a state of a turn at directive `j`, a symbolic walk whose writes pass one evaluated check
(`statesOk`) ends at one of its leaves, with the turn (`TurnAt`), the kept words of std's statics (`StdVals`) and the
named words of the closure's frame as they were.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverX64V3Clmul (walk_df)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- In each of the states `Ss` (a walk's leaves) the writes are allowed (`turnOk`), and none is in a word of the frame at
one of the offsets `os`. -/
def statesOk (sz os : List Nat) (Ss : List SState) : Bool :=
  Ss.all fun S ↦ turnOk sz S.mem && os.all fun o ↦ (List.range 8).all fun j ↦ (findWrite 0 (o + j) S.mem).isNone

end

public section

theorem statesOk_spec {sz os : List Nat} {Ss : List SState} (h : statesOk sz os Ss = true) {S : SState} (hS : S ∈ Ss) :
    turnOk sz S.mem = true ∧ ∀ o ∈ os, ∀ j < 8, findWrite 0 (o + j) S.mem = none := by
  have h1 := List.all_eq_true.1 h S hS
  rw [Bool.and_eq_true] at h1
  exact ⟨h1.1, fun o ho j hj ↦ Option.isNone_iff_eq_none.1
    (List.all_eq_true.1 (List.all_eq_true.1 h1.2 o ho) j (List.mem_range.2 hj))⟩

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {Bs R Us : List Topo.Blk} {Rs : List (BitVec 64 × Nat)}

/-- **One stretch of a turn**, nothing said of the kept statics. -/
theorem turn_walk0 (hp : Placed code k) (hdk : DfKept) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    {st : MachineState} {j : Nat} (hpc : st.pc = Host.addrOf (k + j))
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R st.data)
    {cuts : List Nat} {S : SState} {lv : List Leaf} (hw : run code jumpTargets cuts j S = some lv) {env : Env}
    (he : env.regions = ((fb m, 744) :: Us) ++ Rs) (hd : env.mem0 = st.data.dmem)
    (hro : ∀ r, r ∉ env.roRegions → r < Us.length + 1 + Rs.length → r < Us.length + 1)
    (hU : ∀ b ∈ Us, (b ∈ Bs ∨ b ∈ stdStatics tb) ∧ 0 < b.2)
    (hUU : Us.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hR : ∀ r ∈ Rs, ReadOnly Sc σ c P tb m r)
    (hm : Match env S st.data) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {sz os : List Nat} (hsz : Us.map (·.2) = sz)
    (hok : statesOk sz os (lv.map (·.S)) = true) {L : List (Nat × Nat)} (hL : ∀ x ∈ L, x.1 ∈ os ∧ x.1 + 8 ≤ 744)
    (hwL : FrameWords m st.data L) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧
      TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R st'.data ∧ FrameWords m st'.data L ∧
      SameOutside st.data.dmem st'.data.dmem (WalkW Sc m Us)) st := by
  have hwf : env.WFRo := hi.wfs h hs he hd hro hU hUU hR
  refine (walk_df hp hdk hw hwf hret hpc hm).mono fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  obtain ⟨h1, h2⟩ := statesOk_spec hok (List.mem_map_of_mem hlf)
  have hso := walk_same h hwf he hd hh.1 hsz h1
  refine ⟨lf, hlf, hh, hi.walks h hs hwf he hd hU hh.1 hsz h1 (hdf.trans hi.df), fun x hx ↦ ?_, hso⟩
  have hx' := hL x hx
  exact word_kept hh.1 (b := fb m) (n := 744) (by rw [he]; rfl) hx'.2 (h2 x.1 hx'.1) (by rw [hd]; exact hwL x hx)

/-- **One stretch of a turn.** -/
theorem turn_walk (hp : Placed code k) (hdk : DfKept) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    {st : MachineState} {j : Nat} (hpc : st.pc = Host.addrOf (k + j))
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R st.data) (hv : StdVals tb st.data.dmem)
    {cuts : List Nat} {S : SState} {lv : List Leaf} (hw : run code jumpTargets cuts j S = some lv) {env : Env}
    (he : env.regions = ((fb m, 744) :: Us) ++ Rs) (hd : env.mem0 = st.data.dmem)
    (hro : ∀ r, r ∉ env.roRegions → r < Us.length + 1 + Rs.length → r < Us.length + 1)
    (hU : ∀ b ∈ Us, (b ∈ Bs ∨ b ∈ stdStatics tb) ∧ 0 < b.2)
    (hUU : Us.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hR : ∀ r ∈ Rs, ReadOnly Sc σ c P tb m r)
    (hV : ∀ q, ValStatic tb q → ¬ InBlks Us q) (hm : Match env S st.data)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {sz os : List Nat} (hsz : Us.map (·.2) = sz)
    (hok : statesOk sz os (lv.map (·.S)) = true) {L : List (Nat × Nat)} (hL : ∀ x ∈ L, x.1 ∈ os ∧ x.1 + 8 ≤ 744)
    (hwL : FrameWords m st.data L) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧
      TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R st'.data ∧ StdVals tb st'.data.dmem ∧
      FrameWords m st'.data L ∧ SameOutside st.data.dmem st'.data.dmem (WalkW Sc m Us)) st :=
  (turn_walk0 hp hdk h hs hpc hi hw he hd hro hU hUU hR hm hret hsz hok hL hwL).mono
    fun _ ⟨lf, hlf, hh, hi', hw', hso⟩ ↦ ⟨lf, hlf, hh, hi', vals_same hs hso hV hv, hw', hso⟩

/-- A turn after a stretch of directives that change no memory. -/
theorem StdVals.quiet {d d' : MachineData} (hv : StdVals tb d.dmem) (hq : Quiet d d') : StdVals tb d'.dmem :=
  hv.keep fun q _ ↦ hq.mem q

omit [Host] in
theorem FrameWords.quiet {d d' : MachineData} {L : List (Nat × Nat)} (hw : FrameWords m d L) (hq : Quiet d d') :
    FrameWords m d' L := fun x hx ↦ (hw x hx).of_agree fun _ _ ↦ hq.mem _

end

end ProverAsm.Runtime.X64.PoolInit
