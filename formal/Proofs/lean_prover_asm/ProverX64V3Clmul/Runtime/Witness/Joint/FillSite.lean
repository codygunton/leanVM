import ProverX64V3Clmul.Runtime.Witness.Joint.MlePar
import ProverX64V3Clmul.Runtime.Witness.Joint.MlePre
import ProverX64V3Clmul.Runtime.Witness.Joint.RandomState
import ProverX64V3Clmul.Mle.FillTab.LibStep
import ProverX64V3Clmul.Mle.FillTab.Reach
import ProverAsm.Runtime.LibcWitness.DrainAnswer
import ProverAsm.Runtime.LibcWitness.Room
import ProverAsm.Heavy

/-!
# All premises of `fill_eq_table`'s site beside the library hold together

`fill_site_example`: the host places the prover's functions, and has data in the library's place. Beside it stands one library, whose answers meet `drain`'s contract for this site and the futex wake's. A pool of two
threads is ready, and the function's run from a call with 17 scalars has come to the site. All premises of `pool_siteL` hold there, for the same host, library and state, and each call of `drain` has an answer.

- `data17`, `fill_pre17`: the call with 17 scalars, the least number that uses the pool.
- **The model's `drain` is one thread's**: it makes one claim of all tasks. So this shows that the premises do not contradict each other, and nothing of the real `drain`.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt wrtR HeapInv)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent zs)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (oodRo)
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalParPre length_flatMap_E length_flatMap_K)
open ProverX64V3Clmul.Mle.FillTab (mleDisp FillTabPre stackFor DispParts)

section

/-- 17 scalars, all `0`. -/
def pt17 : List E := List.replicate 17 0

/-- The call's data: that of `mle_eval_par`, and the scalars. -/
def es17 : List Ent := esM ++ [(0x20004000#64, 408, pt17.flatMap E.toBytes)]

/-- The call's regions: the output and the scalars. -/
def rs17 : List (BitVec 64 × Nat) := [(0x21000000#64, 3145728), (0x20004000#64, 408)]

section
variable [Kraken.Labels] [End]

/-- `mle_eval_par`'s call in this memory. -/
def mPar17 (G C : Label → Nat) : MachineData := { mPar G C with dmem := dT G C es17 }

/-- **The call of `fill_eq_table` with 17 scalars.** -/
def mFill17 (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20004000, rsi := 17, rdx := 0x21000000, rcx := 131072 }
  dmem := dT G C es17

end

end

section

theorem data17 : Data es17 where
  len := by
    simp only [es17, esM, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, length_flatMap_K, length_flatMap_E, List.length_replicate]
    decide
  lay := by
    show Commit.LayOk [(0x20003000#64, 64), (0x20003100#64, 72), (0x20004000#64, 408)]
    decide
  area := by
    simp only [es17, esM, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide

section
variable [Kraken.Labels] {G C : Label → Nat} {S : Nat} [End]

theorem stack17 (hS : S ≤ 65536) : StackAt (mPar17 G C) S 0x200F0008 0x20100008 := ⟨rfl, by omega, by decide, by decide⟩

omit [End] in
theorem ro17 : ∀ t ∈ tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel], t ∈ oodRo := fun _ ht =>
  List.mem_append.mpr ((List.mem_append.mp ht).imp (List.mem_append_left _) id)

-- The memory's regions are not to be unfolded.
attribute [local irreducible] dT

/-- The two calls have the same memory and stack. -/
theorem par_mem : (mPar17 G C).dmem = dT G C es17 := by unfold mPar17; dsimp only

theorem fill_mem : (mFill17 G C).dmem = dT G C es17 := by unfold mFill17; dsimp only

/-- `mle_eval_par`'s precondition in this memory. -/
theorem par_pre17 (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    MleEvalParPre (wrt 64) S sT 2 pE wE cellW (scW C) (zs 8) pt3 (mPar17 G C) := by
  have hD := data17
  have hs : StackAt (mPar17 G C) S 0x200F0008 0x20100008 := stack17 hS
  have hx := index_args (G := G) hF hT hD
  have hts := ro17
  exact ⟨rfl, show (0x20100008#64).toNat % 16 = 8 by decide, hs.rtPre hF hD par_mem, pool_readyT hF hT hD,
    ⟨show NoWrap 0x20003000#64 (8 * (zs 8).length) by unfold NoWrap; decide, dT_holds hD (0x20003000#64, 64, (zs 8).flatMap K.toBytes) (List.mem_append_left _ List.mem_cons_self)⟩, rfl,
    dT_holds hD (0x20003100#64, 72, pt3.flatMap E.toBytes) (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl, by decide, dT_mapped (A := 0x20001000) hD (by decide), hs.tables hF hD par_mem fun t ht => oodTables_mem ht,
    fun v hv => vtables_at hF hD oodSlots hv, args_rodata hF hD par_mem fun r h => (List.mem_append.mp h).imp (hts r) List.mem_singleton.mp, (args_call hF).regions hF hT hts hs,
    args_scratch hF hT fun r h => (args_kinds hF r h).imp id (Or.imp id (hts r)), args_panic hF hT hD par_mem (args_kinds hF) hts hs, args_shared hF hT hD par_mem (args_kinds hF) hts hs,
    fun p hp => hs.scratch hF hT hp, hx.1.1, hx.1.2, hx.2, index_at hF hD oodIndex_mem.2⟩

theorem fill_pre17 {Sc : Nat} (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (hc : 160 ≤ Sc) (hn : stackFor 17 Sc ≤ S) :
    FillTabPre (wrt 64) S Sc sT (mleDisp 2 pE wE cellW (scW C) sT.thr) (scW C).lines pt17 (mFill17 G C) := by
  have hD := data17
  have hp := (par_pre17 (G := G) hF hT hS).parts
  have hs : StackAt (mPar17 G C) S 0x200F0008 0x20100008 := stack17 hS
  have hts := ro17
  have hr : ArgRegs rs17 0x200F0008 0x20100008 := arg_regs hF (by decide) (by unfold Apart; decide)
  have hk : ∀ r ∈ rs17 ++ [(itT, 1)] ++ (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]),
      (∀ q, InRange r.1 r.2 q → Calm q) ∨ r = (itT, 1) ∨ r ∈ tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] := fun r h => by
    rcases List.mem_append.mp h with h | h
    · exact (List.mem_append.mp h).imp (hr.calm r) fun h => .inl (List.mem_singleton.mp h)
    · exact .inr (.inr h)
  obtain ⟨h1, h1A, h32, h32a, h32A, h16, h16a, h16A⟩ := ProverX64V3Clmul.Mle.PackedEq.consts_of_parts hp
    (fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)) ((par_pre17 (G := G) hF hT hS).2.2.2.2.2.2.2.2.2.2.1)
  have hp' : DispParts (wrt 64) S sT 2 pE wE cellW (scW C) (rs17 ++ [((scW C).tbs 0 + addrOf inTaskDtpoffLabel, 1)]) _ _ (mPar17 G C) :=
    { rt := hp.rt, ready := hp.ready, regions := hr.regions hF hT hts hs, scratchPre := args_scratch hF hT fun r h => (hk r h).imp id (Or.imp id (hts r)),
      shared := args_shared hF hT hD par_mem hk hts hs, rodata := hp.rodata, offStack := hp.offStack, panicNw := hp.panicNw, inTask := hp.inTask, itMem := List.mem_append_right _ (List.mem_singleton_self _),
      tlsMem := hp.tlsMem, tlsWord := hp.tlsWord, tlsMapped := hp.tlsMapped, vtMem := hp.vtMem, vt := hp.vt, constMem := hp.constMem, const := hp.const }
  have arg : ∀ r ∈ rs17, 0 < r.2 → Mapped (dT G C es17) r.1 r.2 →
      ProverX64V3Clmul.Mle.FillTab.Area S sT (mleDisp 2 pE wE cellW (scW C) sT.thr) (scW C).lines (mPar17 G C) r.1 r.2 := fun r hr h0 hm =>
    ProverX64V3Clmul.Mle.PackedEq.area_of_arg hp' hr h0 (Nat.le_refl _) hm
  have const : ∀ {l : Label} {bs : List UInt8} {n : Nat}, (l, bs) ∈ oodTables → n ≤ bs.length →
      Apart 0x21000000#64 3145728 (addrOf l) n := fun {l bs n} hl hn => by
    have := (ro_place hF (hts (addrOf l, bs.length) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hl, rfl⟩))))).2
    refine .inr (Nat.le_trans (show (addrOf l).toNat + n ≤ 0x5000000 by dsimp only at this; omega) (by decide))
  exact {
    rt := (show StackAt (mFill17 G C) S 0x200F0008 0x20100008 from ⟨rfl, by omega, by decide, by decide⟩).rtPre hF hD fill_mem
    df := rfl
    rsp16 := show (0x20100008#64).toNat % 16 = 8 by decide
    hS := hn
    hSc := hc
    rsi := rfl
    rcx := rfl
    rAt := ProverX64V3Clmul.Mle.MleEval.esAt_of_flatMap (show NoWrap 0x20004000#64 (24 * 17) by unfold NoWrap; decide)
      (dT_holds hD (0x20004000#64, 408, pt17.flatMap E.toBytes) (List.mem_append_right _ List.mem_cons_self))
    rA := arg (0x20004000#64, 408) (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (dT_mapped (A := 0x20004000) hD (by decide))
    out := arg (0x21000000#64, 3145728) List.mem_cons_self (by decide) (dT_mapped (A := 0x21000000) hD (by decide))
    apOR := fun _ => show Apart 0x21000000#64 3145728 0x20004000#64 408 by unfold Apart; decide
    one := h1
    oneA := h1A
    s32 := h32
    s32Al := h32a
    s32A := h32A
    s16 := h16
    s16Al := h16a
    s16A := h16A
    apOConst := ⟨const (bs := LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0)
        (by simp [oodTables, ProverX64V3Clmul.Mle.FillDbl.oneConst]) (by decide),
      const (bs := layersShuffleBytes) (by simp [oodTables, ProverX64V3Clmul.Mle.FillDbl.spill32]) (by decide),
      const (bs := reduceShuffleBytes) (by simp [oodTables, ProverX64V3Clmul.Mle.FillDbl.spill16]) (by decide)⟩
    disp := hp'.dispAt
    stack := hp'.stack
    there := hp'.there }

omit [End] in
/-- The precondition for another runtime, if the memory meets its invariant. -/
theorem fill_for_inv {rt0 rt : Runtime} {Sc : Nat} {σ : RtState} {X : ProverX64V3Clmul.Mle.FillTab.Disp} {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData} (hi : rt.Inv σ m0.dmem)
    (h : FillTabPre rt0 S Sc σ X lines r m0) : FillTabPre rt S Sc σ X lines r m0 := { h with rt := ⟨h.rt.1, hi, h.rt.2.2⟩ }

/-- The heap has room in this memory. -/
theorem heap17 (hF : HostFacts G C) : HeapInv sT (dT G C es17) 0x10000510 :=
  (alloc_ok hF).2.frame fun p hp => dT_heap data17 fun ha => by
    have := own_at hp
    unfold Area at ha
    omega

theorem fill_pre17_room {Sc r : Nat} (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) (hc : 160 ≤ Sc) (hn : stackFor 17 Sc ≤ S) (hr : r ≤ 0x1000000) :
    FillTabPre (wrtR 64 r) S Sc sT (mleDisp 2 pE wE cellW (scW C) sT.thr) (scW C).lines pt17 (mFill17 G C) :=
  fill_for_inv (by rw [fill_mem]; exact ⟨_, heap17 hF, by omega⟩) (fill_pre17 (G := G) hF hT hS hc hn)

end

end

end ProverAsm.Witness.TwoState

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverX64V3Clmul.Mle.EvalPar ProverX64V3Clmul.Mle.FillTab
open ProverAsm.Contract.Commit.Room (blockRoom MallocTo)
open ProverAsm.Witness.TwoState (sT mFill17 pt17)

section

/-- The names that the model library's stand-ins have on this host. -/
abbrev standNames : Names := { topology := some "libcw_topology", once := some "libcw_once", pool := some "libcw_pool" }

theorem mallocR_of [Host] {rt rt' rt'' : Runtime} {S n : Nat} (h : MallocTo rt rt' False S n) (W : ∀ σ d, rt'.Inv σ d → rt''.Inv σ d) : MallocR rt rt'' False S n := fun σ m ⟨a, _, c, d⟩ ↦
  (h σ m ⟨a, d, c⟩).mono fun _ ⟨h1, h2, ⟨⟨σ', hA⟩, hz⟩, hd⟩ ↦ ⟨h1, h2, ⟨σ', d ▸ ⟨⟨hA.1.1, W _ _ hA.1.2.1, hA.1.2.2⟩, hA.2⟩⟩, hd, hz⟩

/-- **All premises of `pool_siteL` at once**, for one program, one library, one pool and one state that the function reaches. -/
def SitePremises : Prop :=
  ∃ (K : Host) (L : @Lib K) (k kt : Nat) (Out : Int64 → Int64) (Sd Sc S : Nat) (σ σc : RtState) (X : ProverX64V3Clmul.Mle.FillTab.Disp) (lines linesc : Nat → BitVec 64 × Nat) (r : List LeanVM.Parameters.E) (m0 : MachineData)
    (lo hi : BitVec 64) (R : Nat) (dz : DataMem) (st : MachineState),
    @NativeRustcX64.Placed K ProverX64V3Clmul.Field.MultilinearFillEqTable.code k ∧ @NativeRustcX64.Placed K ProverX64V3Clmul.Pool.Closure0Closure02.code kt ∧
    (∀ S', (wrt 64).budget ≤ S' → @DrainStep.WakeL K L S') ∧ @DrainStep.DrainOutAt K L [] Out (wrt 64) Sd X.cell X.off ∧ Out (@Host.addrOf K (k + 202)) = @Host.addrOf K (k + 220) ∧
    Sd + drainFrame ≤ Sc ∧ 24 ≤ Sd ∧ (wrt 64).budget ≤ Sd ∧ @FillTabPre (@instLabelsOfHost K) (wrt 64) S Sc σ X lines r m0 ∧ 2 ≤ X.T ∧
    @AtDisp K 159 k (wrt 64) S σ X lines r m0 σc linesc lo hi R dz st ∧
    (∀ s, L.entry s.pc → s.pc = @Kraken.label! (@instLabelsOfHost K) drainLabel ∨ ¬ L.entry (retOf s.data) → ∃ t, L.ans s t)

theorem apart_lib : apart (libcOf standNames) ProverX64V3Clmul.Field.MultilinearFillEqTable.code = true ∧ apart Common.Memcpy.code ProverX64V3Clmul.Field.MultilinearFillEqTable.code = true ∧
    apart Common.Memset.code ProverX64V3Clmul.Field.MultilinearFillEqTable.code = true ∧ apart ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Field.MultilinearFillEqTable.code = true ∧
    apart (libcOf standNames) ProverX64V3Clmul.Pool.Closure0Closure02.code = true := by decide +kernel

/-- On each host with the model library and the functions of the site, from a call in one state. -/
theorem premises_of [M : Host] {kl kc ks ko k kf kt : Nat} (hl : NativeRustcX64.Placed (libcOf standNames) kl) (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code k)
    (hf : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kf) (ht : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kt) (hdf : DfKept) (hno : (libcOf standNames).all noZmmsDf = true)
    {σ : RtState} {X : ProverX64V3Clmul.Mle.FillTab.Disp} {lines : Nat → BitVec 64 × Nat} {r : List LeanVM.Parameters.E} {m0 : MachineData} {room : Nat} (hroom : room = blockRoom 24576 + (blockRoom (24 * 2 ^ (r.length - 10)) + 0))
    (hpre : FillTabPre (wrtR 64 room) 65536 (calleeStack 64) σ X lines r m0) (hn : r.length = 17) (hT : X.T = 2) (htls : TlsGetAddrSpec (wrt 64) (calleeStack 64) X.tb) (hplt : PltJmp "__tls_get_addr") : SitePremises := by
  subst hroom
  have hj : ((ProverX64V3Clmul.Field.MultilinearFillEqTable.code.drop 220).any fun d ↦ match d with | .instr _ => true | _ => false) = true := by decide +kernel
  obtain ⟨a1, a2, a3, a4, a5⟩ := apart_lib
  have nil : ∀ {F : List Directive} {q : Nat}, ∀ i < F.length, 0 < Host.layout.size (q + i) → ∀ l ∈ ([] : List Label), Host.addrOf (q + i) ≠ Kraken.label! l := fun _ _ _ _ h ↦ absurd h List.not_mem_nil
  obtain ⟨L, hd, hw, hlive⟩ := DrainStep.site_library (B := 64) (S := claimStack 64) (cell := X.cell) (off := X.off) hl hdf hno (hl.halt hk a1 hj nil) (hc.halt hk a2 hj nil) (hs.halt hk a3 hj nil) (ho.halt hk a4 hj nil)
  have W : ∀ {r : Nat} σ d, (wrtR 64 r).Inv σ d → (wrt 64).Inv σ d := fun _ _ ⟨h, hi, _⟩ ↦ ⟨h, hi⟩
  have W1 : ∀ σ d, (wrtR 64 (blockRoom 24576 + (blockRoom (24 * 2 ^ (r.length - 10)) + 0))).Inv σ d → (wrtR 64 (blockRoom (24 * 2 ^ (r.length - 10)) + 0)).Inv σ d := fun _ _ ⟨h, hi, hr⟩ ↦ ⟨h, hi, by omega⟩
  obtain ⟨st, σc, linesc, lo, hi, R, dz, h⟩ := reach_site (rt := wrt 64) hk hf W1 W
    (mallocR_of (mallocTo_room hl hdf _ (by decide)) fun _ _ h ↦ h) (mallocR_of (mallocTo_room hl hdf 0 (by positivity)) W) htls hplt hpre hn hT
  have hpre := hpre.weak W
  have e : @instLabelsOfHost (M.mask (MallocStep.Body kl (libcOf standNames).length)) = @instLabelsOfHost M := mask_inst
  have off : ∀ {F : List Directive} {q : Nat}, NativeRustcX64.Placed F q → apart (libcOf standNames) F = true → ∀ i < F.length, ¬ MallocStep.Body kl (libcOf standNames).length (q + i) := fun hq ha i hi ⟨h1, h2⟩ ↦ by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h1
    exact off_of_apart hl hq ha hi j (Nat.lt_of_add_lt_add_left (n := kl) (Nat.lt_of_le_of_lt (Nat.le_of_eq hj.symm) h2)) hj.symm
  refine ⟨M.mask (MallocStep.Body kl (libcOf standNames).length), L, k, kt, fun _ ↦ Host.addrOf (k + 220), claimStack 64, calleeStack 64, 65536, σ, σc, X, lines, linesc, r, m0, lo, hi, R, dz, st,
    hk.mask fun i hi _ ↦ off hk a1 i hi, ht.mask fun i hi _ ↦ off ht a5 i hi, fun S' _ ↦ hw S', hd, (mask_addrOf _).symm, Nat.le_refl _, by decide, by decide, ?_, Nat.le_of_eq hT.symm, ?_, ?_⟩
  · rw [e]; exact hpre
  · refine @AtDisp.mk (M.mask (MallocStep.Body kl (libcOf standNames).length)) 159 k (wrt 64) 65536 σ X lines r m0 σc linesc lo hi R dz st (h.pc.trans (mask_addrOf _).symm) h.rsp h.df ?_ h.r15 ?_ ?_ h.n16 h.rows ?_ ?_ ?_ h.words h.lowCap h.highCap h.distinct h.fresh
    all_goals rw [e]
    · exact h.rbx
    · exact h.agree
    · exact h.itSet
    · exact h.mid
    · exact h.low
    · exact h.high
  · rw [e]; exact hlive

end

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

section

/-- **The premises hold together**, on the host with the prover's functions. -/
theorem fill_site_example : SitePremises := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨_, _, _, _, _, _, k, kf, kt, P⟩ := mle_premises
  obtain ⟨⟨kl, hl⟩, ⟨kc, hc⟩, ⟨ks, hs⟩, -⟩ := stand_placed
  obtain ⟨ko, ho⟩ := placedS_Isa_OnceCall
  exact premises_of hl hc hs ho P.fill P.doubling P.job dfKeptS flagsS rfl
    (TwoState.fill_pre17_room factsS threadsS (Nat.le_refl _) (by decide) (by decide) (by decide)) (by decide) rfl (cContracts hl flagsS hc hs).tls P.plt

end

#guard_axioms fill_site_example

end ProverX64V3Clmul.Runtime.Witness.Joint
