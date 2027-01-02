import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Live
import ProverX64V3Clmul.Runtime.StopAbort
import ProverAsm.Runtime.X64.ReserveVerifier
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Runtime.Mono
import ProverAsm.Bus.X64.LayoutOf.Tail.End.Format
import ProverAsm.Contract.Prove.LayoutFormat
import ProverAsm.Heavy

/-!
# From the commitment to the call of `prove_balance`

`commitToBus`: from 3748, `prove_execution` comes to the call of `prove_balance`, or an allocation that it names was refused.

`commit_run` is the code, `given` what it reads, `Joined.bus_call` the cut at the call. Here the library's contracts come from the execution (`ProveLibraryDf`), and the callees' from their placed code.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock)

set_option maxRecDepth 2000

/-! ## The ends -/

/-- The allocations of the stretch, by the directive of the call. -/
theorem bus_allocs : ∀ c ∈ [("malloc@GOTPCREL", 3755), ("malloc@GOTPCREL", 3768), ("malloc@GOTPCREL", 4270), (allocL, 4370), (allocL, 4438), (allocL, 4502), ("malloc@GOTPCREL", 4569), ("malloc@GOTPCREL", 4598)],
    (c.2, c.1) ∈ (callsIn execCode 3748 4853).map fun c ↦ (c.1, c.2.getD "") := by decide +kernel

theorem bus_alloc : allocOf.lookup allocL = some (allocL, (· = 0)) := rfl

/-- The two functions of the stretch that may end in a refused allocation. -/
theorem bus_subs : ∀ l ∈ [tablesL, reserveL], l ∈ (((callsIn execCode 3748 4853).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup := by decide +kernel

theorem bus_ends [Host] {cd : Nat} {s0 : MachineState} {R : MachineState → Prop} (h : ∀ st, StageStop (stageOf execCode cd 3748 4853) s0 st → R st) : Ends s0 cd R := by
  refine ⟨fun c hc st' h1 h2 ↦ h st' ?_, fun l hl c st' h1 h2 h3 h4 ↦ h st' (.sub (sub_mem (bus_subs l hl)) h1 h2 ⟨h3, h4⟩)⟩
  have key : ∀ (l : Label) (f : Label) (i : Nat), (i, l) ∈ (callsIn execCode 3748 4853).map (fun c ↦ (c.1, c.2.getD "")) → allocOf.lookup l = some (f, (· = 0)) → AnsweredVia s0 f (Host.addrOf (cd + (i + 1))) (· = 0) (fun _ _ ↦ True) st' → StageStop (stageOf execCode cd 3748 4853) s0 st' :=
    fun l f i h3 h4 h5 ↦ .lib (lib_mem (k := cd) h3 h4) h1 h5
  have A := bus_allocs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key _ _ 3755 (A ("malloc@GOTPCREL", 3755) (by simp)) malloc_alloc h2
  · exact key _ _ 3768 (A ("malloc@GOTPCREL", 3768) (by simp)) malloc_alloc h2
  · exact key _ _ 4270 (A ("malloc@GOTPCREL", 4270) (by simp)) malloc_alloc h2
  · exact key _ _ 4370 (A (allocL, 4370) (by simp)) bus_alloc h2
  · exact key _ _ 4438 (A (allocL, 4438) (by simp)) bus_alloc h2
  · exact key _ _ 4502 (A (allocL, 4502) (by simp)) bus_alloc h2
  · exact key _ _ 4569 (A ("malloc@GOTPCREL", 4569) (by simp)) malloc_alloc h2
  · exact key _ _ 4598 (A ("malloc@GOTPCREL", 4598) (by simp)) malloc_alloc h2

/-! ## The constants -/

private theorem run_const1 : (cntL, [99, 110, 116]) ∈ proveImageAll.tables := by decide +kernel
private theorem run_const2 : (basesL, basesB) ∈ proveImageAll.tables := by decide +kernel
private theorem run_const3 : ∀ c ∈ spanC, (c.1, bytes8 c.2) ∈ proveImageAll.tables := by decide +kernel
private theorem run_const4 : ∀ c ∈ spanC, (c.1, 32) ∈ proveImageAll.aligns := by decide +kernel
private theorem run_const5 : ∀ c ∈ spanC, (bytes8 c.2).length = 32 := by decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData}

theorem consts_at (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) : Consts S σ' T' pool' wp' tb cell sc' own [] (atEntry mx m) := by
  have ro : ∀ {l : Label} {bs : List UInt8} {n : Nat}, (l, bs) ∈ proveImageAll.tables → bs.length = n → 0 < n → RoAt S σ' T' pool' wp' tb cell sc' own [] (atEntry mx m) [(addrOf l, n)] ∧ BytesAt m.dmem (addrOf l) bs := fun {l bs n} h e h0 ↦ by
    subst e
    refine ⟨C.image_ro fun r hr ↦ ?_, (C.file.table _ h).1⟩
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨table_fixed h, h0⟩
  refine ⟨ro run_const1 rfl (by decide), ro run_const2 (by decide +kernel) (by decide), fun c hc ↦ ?_⟩
  obtain ⟨h4, h5⟩ := ro (run_const3 c hc) (run_const5 c hc) (by decide)
  exact ⟨h4, h5, C.link.align _ (run_const4 c hc)⟩

/-- **The linked file's objects, for a callee** that is entered with the frame's words at 480 as its result. -/
theorem image_read {I : Image} (hI : I.Sub proveImageAll) (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 m) {Sr : Nat} (hSr : Sr + 2944 ≤ S) : ImageRead I σ' Sr [(xf mx 480, 24)] m := by
  have hf : ∀ r ∈ I.fixed, r ∈ proveImageAll.fixed := fun r hr ↦ hI.fixed hr
  have H := C.home
  have K : KeptAt rt S σ' T' pool' wp' tb cell sc' (2936 + 8) own own (atEntry mx m) σ' sc'.lines own m := C.start
  have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
  have hS := C.room
  refine ⟨C.link.of_sub hI, C.file.of_sub hI, fun r hr i hi ↦ (C.free_fixed ⟨r, hf r hr, inRange_lt' hi⟩).map, fun r hr q hq ↦ ?_⟩
  have F := C.free_fixed ⟨r, hf r hr, hq⟩
  have hst : scratchRet m Sr q → scratchRet (atEntry mx m) S q := fun hx ↦ stk_ret H (K.callee_ret H (by omega) (by omega) hx)
  rw [Cut.at_ret] at hst
  refine ⟨F.rt, fun hx ↦ F.stack (hst hx), fun ⟨r', hr', hx⟩ ↦ F.stack ?_⟩
  obtain rfl := List.mem_singleton.mp hr'
  have hx : (q - xf mx 480).toNat < 24 := hx
  have e : q = xf mx (480 + (q - xf mx 480).toNat) := by rw [xf_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  have h4 : (xf mx (480 + (q - xf mx 480).toNat)).toNat = (rspOf mx).toNat - 2936 + (480 + (q - xf mx 480).toNat) := H.xgf_nat (o := 480 + (q - xf mx 480).toNat) (by omega)
  exact H.stkR.mpr (show (rspOf mx).toNat - S ≤ _ ∧ _ < (rspOf mx).toNat + 8 by omega)

end

private theorem placed_fn [Host] (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : ProverAsm.Statement.X64.proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)


/-- **The functions that the stretch calls.** -/
theorem libs_at [Host] {rt : Runtime} {Sb Sw So : Nat} {tb cell : BitVec 64} {off : Nat} {szs : NativeRustc.ElfWitness.Sizes} {secs : List (NativeRustc.ElfWitness.FlatSec Instr ConstExpr)} {p q v : NativeRustc.ElfWitness.FlatSec Instr ConstExpr}
    (B : ProveLibraryDf rt Sb Sw So tb cell off) (hl : ListPlaced) (E : LayoutSecs szs secs p q v) (hHole : HoleOff rt) : Libs rt (Sb - 1024) (2 * rt.budget + 5056) := by
  obtain ⟨⟨-, -, mcpy, mmov, mset, -, mal, -, real, pos, fre, -⟩, -, -⟩ := B.contracts
  have hb := B.layout
  have up : rt.budget ≤ 2 * rt.budget + 5056 := by omega
  have up1 : rt.budget ≤ rt.budget + 176 := by omega
  obtain ⟨k1, p1⟩ := placed_fn hl 4 (b := 42) rfl rfl
  obtain ⟨k2, p2⟩ := placed_fn hl 10 (b := 51) rfl rfl
  obtain ⟨k3, p3⟩ := placed_fn hl 4 (b := 38) rfl rfl
  exact
    { malloc := mal.up up
      free := fre.up up
      copy := mcpy.up up
      cmp := B.df.bcmp.up up
      alloc := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec p1 (mal.up up) pos (by omega)
      hole := hHole
      grow := ProverAsm.Runtime.X64.ReserveVerifier.reserve_verifier_alloc p2 p3 mal real (by omega) (by decide)
      tables := ProverAsm.Bus.X64.LayoutOf.Tail.End.tablesImage_alloc (ProverAsm.Contract.Prove.PlacedCode.placedT hl) (layoutLinked_of_secs E.ok E.prefixIn E.headIn E.writeIn E.prefixAt E.headAt E.writeAt E.prefixPos E.headPos E.headLen E.writeLen)
        (mal.up up1) (real.up up1) (fre.up up1) (mset.up up1) (mcpy.up up1) (mmov.up up1) (by omega) (by omega)
      flushes := placed_fn hl 13 (b := 27) rfl rfl
      forms := placed_fn hl 13 (b := 31) rfl rfl
      room := by omega
      room96 := by omega
      noTable := placed_fn hl 13 (b := 49) rfl rfl }

/-- A region off the stack is off a smaller one. -/
theorem offStack_le [Kraken.Labels] {m : MachineData} {S Sr : Nat} {a : BitVec 64} {n : Nat} (h : OffStack m S a n) (hS : S ≤ (rspOf m).toNat) (hle : Sr ≤ S) : OffStack m Sr a n := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  unfold Apart at h2 ⊢
  rw [Fragment.sub_toNat (by omega)] at h2 ⊢
  omega

set_option maxHeartbeats 1000000 in
/-- **C8.01, the second part**: from 3748 to the call of `prove_balance`. -/
theorem commitToBus [Host] : CommitToBus := by
  intro cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx r i H j hj ⟨W, z, ps, σ', T', pool', wp', sc', own, t, q, stack, bufs, zb, columns, layout, L, program, bytes, R⟩
  obtain ⟨_, _, _, ctx, _, Sw, _, _, _, _, _, _, _, ⟨e1, e2⟩, K, hl, -, -, ⟨szs, secs, sp, sq, sv, hE⟩, Blib, -, hHole, -, AP, hr, hbase, -⟩ := H
  have hb := Blib.layout
  rw [← e1] at hb Blib
  have hI : ∃ unit R buf cap, CallImage proveImageAll σ tb offS S unit R buf cap mx := ⟨_, _, _, _, e2 ▸ AP.pool.image⟩
  have F : Libs rt S (2 * rt.budget + 5056) := e2 ▸ libs_at Blib hl hE hHole
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcb, -⟩ := K.build
  have hpl : Placed peCode cd := hcb.main
  have hS : 3056 ≤ S := by omega
  have C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 0 (r j).data := ⟨R.kept, hI, hS⟩
  obtain ⟨pl, po, pi, bP, bQ, bC, bo, bi, G⟩ := given R C
  obtain ⟨b1, b2⟩ := bus_bounds
  have hpc := R.pc
  rw [b1] at hpc ⊢
  rw [b2]
  obtain ⟨g0, g1, g2, g3, -, -, -, g7⟩ := R.program
  have small : ∀ {b : BitVec 64} {xs : List LeanVM.Parameters.K}, KsAt (r j).data.dmem b xs → xs.length < 2 ^ 64 := fun {b xs} h ↦ by
    have h := h.1
    unfold NoWrap at h
    omega
  have start : Nw rt S σ' T' pool' wp' tb cell sc' own own (atEntry mx (r j).data) sc'.lines own (r j).data.dmem (r j) 2936 [] σ' own (r j) :=
    ⟨C.start, own_nodup C.start, fun _ h ↦ h, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, .refl _⟩
  have D : PlAt (atEntry mx (r j).data) own (r j).data.dmem pl q stack.length (tauOf W) (ProverAsm.Model.Witness.Columns.stackedPlacements W.layout) (qkOf W) :=
    ⟨fun p hp ↦ G.plAt.ws p hp, G.plAt.block, G.plAt.entry, G.plAt.fits, G.plAt.first, G.plAt.slots, G.plAt.tau, G.plAt.small⟩
  have DO : VirtAt (atEntry mx (r j).data) own (r j).data.dmem 1848 36 po bo (outLen W) := ⟨G.outs.ws, G.outs.block, G.outs.entry⟩
  have DI : VirtAt (atEntry mx (r j).data) own (r j).data.dmem 1872 27 pi bi (inLen W) := ⟨G.ins.ws, G.ins.block, G.ins.entry⟩
  have Ro : RoAt S σ' T' pool' wp' tb cell sc' own [] (atEntry mx (r j).data) [(program, 152)] := C.free_ro (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨show 0 < 152 by decide, g0⟩) fun p ⟨r, hr, hp⟩ ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact (g7 p (.inl hp)).1
  refine (Eventually.along_trace (P := fun st ↦ (∃ W z ps σ' T' pool' wp' sc' own a q stack bufs zb, BusCall cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps σ' T' pool' wp' sc' own a q stack bufs zb st) ∨
    StageStop (stageOf execCode cd 3748 4853) (r j) st) ?_ hr hbase rfl)
  refine commit_run C.home hpl F (bus_ends fun st h ↦ .inr h) (consts_at C) start hpc rfl (fun p hp ↦ G.sides p hp) R.bound (fun σ'' own'' Xs st N hdi hrt hcr ↦ ?_) D g1 DO DI (fun j hj ↦ small (G.outAt j hj).2.2.1) (fun j hj ↦ small (G.inAt j hj).2.2.1) Ro g2 g3
    fun st' σ'' own'' sl sp q0 q1 q2 a0 a1 a2 a3 A ↦ .done _ (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, Joined.bus_call ⟨R, C, G, A, a0, a1, a2, a3⟩ hHole⟩)
  -- the call of `tables`
  have C1 : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ'' T' pool' wp' sc' own'' 8 st.data := C.next (δ' := 8) N.kept
  have H := C1.home
  have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
  have e3 : (rspOf st.data).toNat = (rspOf mx).toNat - 2944 := by rw [C1.start.rsp]; exact H.sub (by omega)
  have hdi' : reg st.data .rdi = xf mx 480 := hdi
  have hSr : 2 * rt.budget + 5056 + 2944 ≤ S := by omega
  have i1 := image_read layout_sub_proveAll C1 hSr
  have i2 := image_read format_sub_proveAll C1 hSr
  rw [← hdi'] at i1 i2
  refine ⟨tablesPre_of_image hrt hcr.1 (fun i hi ↦ ?_) ?_ hcr.2 i1, i1, i2⟩
  · rw [hdi', ← xf_add]
    exact C1.start.stk_map H (H.xslot_stk (o := 480 + i) (by omega))
  · have h := (call_all C1 (fr := [⟨none, 480, 24⟩]) (bs := []) (by simp) (List.pairwise_singleton _ _) List.nodup_nil (fun _ h ↦ absurd h List.not_mem_nil) (Ro := []) fun _ h ↦ absurd h List.not_mem_nil).1.1.1 (xf mx 480, 24) (List.mem_append_left _ List.mem_cons_self)
    rw [hdi']
    refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨offStack_le h.1 (by omega) (by omega), h.2⟩

#guard_axioms commitToBus

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
