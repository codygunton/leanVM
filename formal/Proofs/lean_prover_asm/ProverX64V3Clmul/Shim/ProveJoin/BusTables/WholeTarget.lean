import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Entry
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Call
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Stages
import ProverX64V3Clmul.Field.Powers
import ProverAsm.Bus.X64.TableInputs.Powers
import ProverAsm.Bus.X64.TableInputs.Scaled.Spec
import ProverAsm.Transcript.X64Tier.Duplex
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# C8.08: from the bus's return to the call of the table sumcheck

**`BusToTables`**, proved by `busToTables`: `prove_execution` draws `ξ`, makes the six inputs and calls `table_sumcheck::prove`, or an allocation that it names was refused.

`run` is the code, `entry` the start, `table_call` the callee's precondition. Here the library's contracts come from the execution (`ProveLibraryDf`), and the callees' from their placed code.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Bus.TableInputs ProverAsm.Bus.X64.BodyKit ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverAsm.Statement.TranscriptTier (duplexed FsAt)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier

set_option maxRecDepth 2000

/-- The stretch is directives 4854 to 5289. -/
theorem stretch_bounds : busNext = 4854 ∧ tableCall = 5289 := by decide +kernel

/-- The three functions of the stretch that may end in a refused allocation. -/
theorem stretch_subs : ∀ l ∈ [powersLabel, scaledLabel, coreReserveSym],
    l ∈ (((callsIn execCode 4854 5289).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup :=
  List.forall_mem_cons.2 ⟨callee_of_site 4872 (by decide +kernel) (by decide +kernel), List.forall_mem_cons.2 ⟨callee_of_site 4958 (by decide +kernel) (by decide +kernel),
    List.forall_mem_singleton.2 (callee_of_site 5257 (by decide +kernel) (by decide +kernel))⟩⟩

/-- Its own allocation is the array's. -/
theorem stretch_malloc : (4874, "malloc@GOTPCREL") ∈ (callsIn execCode 4854 5289).map fun c ↦ (c.1, c.2.getD "") := by decide +kernel

theorem malloc_alloc : allocOf.lookup "malloc@GOTPCREL" = some ("malloc", (· = 0)) := rfl

/-- An allocation that the code names is one of its stage's. -/
theorem lib_mem [Host] {F : List Directive} {k lo hi i : Nat} {l f : Label} {fails : BitVec 64 → Prop} (h : (i, l) ∈ (callsIn F lo hi).map fun c ↦ (c.1, c.2.getD "")) (h2 : allocOf.lookup l = some (f, fails)) :
    (⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ (stageOf F k lo hi).libs := by
  refine List.mem_filterMap.mpr ⟨(i, l), h, ?_⟩
  show (allocOf.lookup l).map _ = _
  rw [h2]
  rfl

/-- So is a function that it calls. -/
theorem sub_mem [Host] {F : List Directive} {k lo hi : Nat} {l : Label} (h : l ∈ (((callsIn F lo hi).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup) :
    SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort ∈ (stageOf F k lo hi).subs := List.mem_map.mpr ⟨l, h, rfl⟩

theorem vec_exit [Host] {st : MachineState} (h1 : st.pc = Kraken.label! handleL) (h2 : reg st.data .rdi = 8#64) (why : Host.refuses) : RefusedExit st := .inl ⟨h1, by rw [h2]; decide, why⟩

private theorem placed_at [Host] (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : ProverAsm.Statement.X64.proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

section
variable {own own' rest : List (BitVec 64 × Nat)} {d d' : DataMem}

/-- **The transcript's state in a later memory**: the sponge as it is now, the other words of the structure and the blocks as they were. -/
theorem ps_keep {σ σ' : RtState} {p : BitVec 64} {sp sp' : Sponge} {proof : List UInt8} {h : TranscriptTier.PsHeap} (hP : TranscriptTier.ProverStateAt σ d p sp proof [] h) (hF : FsAt d' p sp')
    (hs : ∀ i, 240 ≤ i → i < 288 → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) (hb : ∀ c ∈ h.blocks, c ∈ σ'.live ∧ Mapped d' c.1 c.2 ∧ ∀ q, InRange c.1 c.2 q → d'.get? q = d.get? q) :
    TranscriptTier.ProverStateAt σ' d' p sp' proof [] h := by
  obtain ⟨-, ⟨⟨w1, w2, w3, w4⟩, l1, b1⟩, ⟨v1, v2, v3, v4⟩, l2, l3, -, hd⟩ := hP
  have W : ∀ {o v : Nat} {x : BitVec 64}, WordAt d x 8 v → x = p + BitVec.ofNat 64 o → 240 ≤ o → o + 8 ≤ 288 → WordAt d' x 8 v := fun {o v x} hw e h1 h2 ↦ hw.of_agree fun i hi ↦ by
    rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (by omega) (by omega)
  have e : ∀ a b, p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have live : ∀ {bs : List (BitVec 64 × Nat)}, TranscriptTier.BlocksLive σ d bs → (∀ c ∈ bs, c ∈ h.blocks) → TranscriptTier.BlocksLive σ' d' bs := fun hl hm c hc ↦ ⟨(hb c (hm c hc)).1, (hb c (hm c hc)).2.1, (hl c hc).2.2⟩
  have m1 : ∀ c ∈ h.proof.block 1, c ∈ h.blocks := fun c hc ↦ List.mem_append_left _ (List.mem_append_left _ hc)
  refine ⟨hF, ⟨⟨W w1 rfl (by decide) (by decide), W w2 (e 240 8) (by decide) (by decide), W w3 (e 240 16) (by decide) (by decide), w4⟩, live l1 m1, fun i hi ↦ ?_⟩, ⟨W v1 rfl (by decide) (by decide), W v2 (e 264 8) (by decide) (by decide), W v3 (e 264 16) (by decide) (by decide), v4⟩,
    live l2 fun c hc ↦ List.mem_append_left _ (List.mem_append_right _ hc), l3, fun i hi ↦ absurd hi (Nat.not_lt_zero i), hd⟩
  refine ((hb (h.proof.ptr, 1 * h.proof.cap.toNat) (m1 _ ?_)).2.2 _ (inRange_lt' (by simp only; omega))).trans (b1 i hi)
  unfold TranscriptTier.VecHdr.block
  rw [ite_eq_right fun h0 ↦ ?_]
  · exact List.mem_singleton.mpr rfl
  · rw [h0] at w4
    exact absurd (Nat.lt_of_lt_of_le hi w4) (Nat.not_lt_zero i)

/-- What the code holds after the bus, over more blocks. -/
theorem afterBus_mono {T : Nat} {x : ProverAsm.Statement.Input} {W : Witness} {z : List E × E} {mx m : MachineData} {a : BalanceArgs} {s : BusState} {q zb : BitVec 64} {stack : List K} {bufs : DataBufs} (h : AfterBus own T x W z mx a s q stack bufs zb m)
    (ho : ∀ c ∈ own, c ∈ own') : AfterBus own' T x W z mx a s q stack bufs zb m := by
  obtain ⟨v1, v2, v3⟩ := h.views
  refine ⟨h.data, ⟨v1, v2, fun i hi ↦ ?_⟩, h.columns, (commitment_keep h.commitment (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun c hc _ ↦ ⟨ho c hc, fun _ _ ↦ rfl⟩).1, claimsHeld_keep h.claims (fun _ _ _ _ ↦ rfl) ho fun _ _ ↦ rfl,
    vecHeld_keep h.point (fun _ _ _ _ ↦ rfl) ho fun _ _ ↦ rfl⟩
  have := v3 i hi
  cases hp : W.layout.placements.getD i none with
  | some p => rw [hp] at this; exact this
  | none => rw [hp] at this; exact held_sub this ho

open ProverX64V3Clmul.DropGlue (vecFree ptrOf) in
/-- What the drop of a `Vec` frees, by its words. -/
theorem vecFree_at {p ptr : BitVec 64} {cap : Nat} (h0 : WordAt d p 8 cap) (h1 : WordAt d (off p 8) 8 ptr.toNat) : vecFree d p = if cap = 0 then [] else [ptr] := by
  have z0 : ProverAsm.Model.End.fieldOf d p 0 = cap := by
    have := h0.2
    unfold ProverAsm.Model.End.fieldOf
    simpa using this
  have z1 : ptrOf d p 1 = ptr := by
    have : ProverAsm.Model.End.fieldOf d p 1 = ptr.toNat := h1.2
    unfold ptrOf
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold vecFree
  rw [z0, z1]

/-- **The six inputs have their own blocks.** -/
theorem inputs_own {L : LoopIn} {arr : BitVec 64} {g : Nat → Bufs3} (D : Done L arr g 6 d) (hw : ∀ t < 6, 0 < L.wid t ∧ L.wid t < 2 ^ 64) : InputsOwn ((arr, 576) :: (inputBlocks L g 6 ++ rest)) rest d arr := by
  refine ⟨inputBlocks L g 6, rfl, ?_⟩
  unfold inputBlocks
  rw [List.map_flatMap]
  refine List.flatMap_congr fun t ht ↦ ?_
  have ht := List.mem_range.mp ht
  obtain ⟨X, F⟩ := D t ht
  obtain ⟨w1, w2⟩ := hw t ht
  have hc := F.cap
  have N : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have e : ∀ x y, off (off arr x) y = arr + BitVec.ofNat 64 (x + y) := fun x y ↦ off_add _ _ _
  have a0 : WordAt d (off arr (tableInputBytes * t)) 8 (L.wid t) := by
    have : WordAt d _ 8 (BitVec.ofNat 64 (L.wid t)).toNat := X.words 0 (by omega)
    rwa [N w2] at this
  have a1 : WordAt d (off (off arr (tableInputBytes * t)) 8) 8 (g t).cp.toNat := by rw [e]; exact X.words 1 (by omega)
  have a2 : WordAt d (off arr (tableInputBytes * t + 24)) 8 (g t).cap := by
    have : WordAt d _ 8 (BitVec.ofNat 64 (g t).cap).toNat := X.words 3 (by omega)
    rwa [N (by omega)] at this
  have a3 : WordAt d (off (off arr (tableInputBytes * t + 24)) 8) 8 (g t).pp.toNat := by rw [e]; exact X.words 4 (by omega)
  rw [vecFree_at a0 a1, vecFree_at a2 a3, ite_eq_right (by omega)]
  show (g t).cp :: (prodBlock (g t).pp (g t).cap).map (·.1) = _
  unfold prodBlock
  split <;> rfl

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables

namespace Deployment.C8.Target

open ProverX64V3Clmul.Shim.ProveJoin.BusTables
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Bus.TableInputs ProverAsm.Bus.X64.BodyKit ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverAsm.Statement.TranscriptTier (duplexed FsAt)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier

/-- **C8.08, the stretch**: from the bus's return to the call of the table sumcheck. It draws `ξ` and makes the six inputs. -/
def BusToTables [Host] : Prop := Stretch busNext tableCall (fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j ↦ BusReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j)
  fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r _ j ↦ TablesCalled cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r j

/-- **`BusToTables` holds**, with no premise. -/
theorem busToTables [Host] : BusToTables := by
  intro cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx r i H j hj ⟨W, z, ps, σ', T', pool', wp', sc', own, a, q, stack, bufs, zb, c, hic, hcj, A, B⟩
  obtain ⟨_, _, _, ctx, _, Sw, _, _, _, _, _, _, _, ⟨e1, e2⟩, K, hl, -, -, -, Blib, -, -, -, AP, hr, hbase, -⟩ := H
  obtain ⟨b1, b2⟩ := stretch_bounds
  have hS : rt.budget + 127424 ≤ S := by
    have := Blib.build
    rw [e1, e2]
    omega
  have hI : ∃ unit R buf cap, CallImage proveImageAll σ tb offS S unit R buf cap mx := ⟨_, _, _, _, e2 ▸ AP.pool.image⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcb, -⟩ := K.build
  have hpl : Placed peCode cd := hcb.main
  -- the library and the callees
  obtain ⟨⟨-, -, mcpy, -, -, -, mal, -, real, -, fre, -⟩, -, -⟩ := Blib.contracts
  rw [← e1] at mcpy mal real fre
  obtain ⟨k1, p1⟩ := placed_at hl 0 (b := 2) rfl rfl
  obtain ⟨k2, p2⟩ := placed_at hl 3 (b := 4) rfl rfl
  obtain ⟨k3, p3⟩ := placed_at hl 12 (b := 2) rfl rfl
  obtain ⟨k4, p4⟩ := placed_at hl 10 (b := 47) rfl rfl
  obtain ⟨k5, p5⟩ := placed_at hl 10 (b := 13) rfl rfl
  have hup : rt.budget ≤ rt.budget + 512 := by omega
  have X : Libs rt (rt.budget + 512) := ⟨fre.up hup, mcpy.up hup, ProverX64V3Clmul.Runtime.reserve_core_few p4 p5 mal real (by omega) (by decide) (by decide) (by decide) (by decide), ProverAsm.Bus.X64.TableInputs.Scaled.scaledSpec p1 mal (show rt.budget + 80 ≤ _ by omega)⟩
  have hpw : PowersSpec rt (rt.budget + 512) := ProverAsm.Bus.X64.TableInputs.powersSpec p2 mal (show rt.budget + 160 ≤ _ by omega)
  have hdu := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec p3
  -- the start
  obtain ⟨σ1, lines, ownB, s, sp, bytes, pv, b, C1, hpc, hrbx, run1, hg, hP, hpv, hqB, hrest, N⟩ := entry A B hI (by omega)
  obtain ⟨⟨t, ht, hW⟩, -⟩ := id A.start
  obtain ⟨t1, t2, t3, t4, t5⟩ := A.transcript
  have run0 := run1
  rw [A.data.1] at run0
  have V : BusValues W a s := ⟨⟨_, _, _, hW⟩, A.data.1, A.data.2, A.views.2.1, by rw [A.data.1]; exact point_length run0, A.call.inputs.bounded⟩
  have hsz : ∀ l < 3, (sideForms a s l).size = 6 := fun l hl ↦ (sideForms_ok ⟨_, _, V.blocks.1⟩ V.point hl).1
  obtain ⟨P, zp, G0, -, -⟩ := N.given hsz (ProverAsm.Statement.Transcript.sampled sp).1 0
  have hdraw := ProverAsm.Transcript.X64Tier.sampled_none hg
  have hnum := busLoop_nums hW A.data.1 V.count V.point V.bounded (ProverAsm.Statement.Transcript.sampled sp).1 P b 0
  rw [t3] at hP
  rw [show balanceCall + 1 = 4854 from b1] at hpc
  rw [b1, b2]
  refine (Eventually.along_trace (P := fun st ↦ (∃ W z ps sp0 σ' T' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb, TablesAt cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps sp0 σ' T' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb st) ∨
    StageStop (stageOf execCode cd 4854 5289) (r j) st) ?_ hr hbase rfl)
  refine run C1.home X (mal.up hup) hpw hdu (Sr := rt.budget + 512) (by omega) (by omega) hpl C1.run_ro hnum (fun st' h1 h2 why h3 ↦ .inr ?_) (fun l hl c st' h1 h2 h3 h4 ↦ .inr ?_) hpc C1.start (.refl _) G0 hrbx hP.1 hg (by rw [← busLoop_powers, hdraw])
    fun st' σ'' arr g L' ⟨pow, hL'⟩ h1 h2 hk hal D i1 i2 i3 i4 i5 i6 hF f o re ↦ .inl ?_
  · exact .lib (lib_mem (k := cd) stretch_malloc malloc_alloc) (vec_exit h1 h2 why) h3
  · exact .sub (sub_mem (k := cd) (stretch_subs l hl)) h1 h2 ⟨h3, h4⟩
  -- the call
  · subst hL'
    have C2 := C1.next (δ' := 8) hk
    have fr : ∀ {o n : Nat}, clear runW o n = true → o + n ≤ 2888 → ∀ i < n, st'.data.dmem.get? (xf mx o + BitVec.ofNat 64 i) = (r j).data.dmem.get? (xf mx o + BitVec.ofNat 64 i) := fun hc ho i hi ↦ f.byte hc ho hi
    have N2 : BusNow (own.filter (· ∉ a.ps.proofBlock) ++ ownB) ownB { a.ps.heap with proof := pv } b T' x W z mx a s q stack bufs zb st'.data := N.keep hW (fun r hr i hi ↦ by
      have hc : ∀ r ∈ nowFrame, clear runW r.1 r.2 = true ∧ r.1 + r.2 ≤ 2888 := by decide
      obtain ⟨c1, c2⟩ := hc r hr
      rw [xf_add]
      exact fr c1 c2 i hi) o
    have nA : a.ps.heap.blocks.Nodup := by
      obtain ⟨b', h, -⟩ := A.live
      exact (List.nodup_append.mp (List.nodup_append.mp h.held.2.2.1).1).1
    have hbl : ∀ c ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks, c ∈ pv.block 1 ∨ c ∈ own.filter (· ∉ a.ps.proofBlock) := fun c hc ↦ by
      have eA : a.ps.heap.blocks = a.ps.proofBlock ++ (a.ps.heap.openings.block TranscriptTier.vecSize ++ a.ps.heap.slots.flatMap (·.block 1)) := by
        unfold TranscriptTier.PsHeap.blocks PsArgs.proofBlock
        rw [List.append_assoc]
      unfold TranscriptTier.PsHeap.blocks at hc
      rw [List.append_assoc] at hc
      refine (List.mem_append.mp hc).imp_right fun hc ↦ ?_
      rw [eA] at nA
      exact hrest c (eA ▸ List.mem_append_right _ hc) fun h ↦ (List.nodup_append.mp nA).2.2 c h c hc rfl
    have hh : ∀ c ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks, c ∈ own.filter (· ∉ a.ps.proofBlock) ++ ownB := fun c hc ↦ (hbl c hc).elim (fun h ↦ List.mem_append_right _ (hpv c h)) fun h ↦ List.mem_append_left _ h
    have nd1 := own_nodup C1.start
    have sub2 : ∀ c ∈ own.filter (· ∉ a.ps.proofBlock) ++ ownB, c ∈ (arr, 576) :: (inputBlocks (busLoop a s (ProverAsm.Statement.Transcript.sampled sp).1 P b pow) g 6 ++ (own.filter (· ∉ a.ps.proofBlock) ++ ownB)) := fun c hc ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hc)
    have hP2 : TranscriptTier.ProverStateAt σ'' st'.data.dmem (xf mx 960) (duplexed sp) (a.ps.proof ++ bytes) [] { a.ps.heap with proof := pv } := ps_keep hP hF (fun i h1 h2 ↦ by
        have := fr (o := 1200) (n := 48) (by decide) (by decide) (i - 240) (by omega)
        rwa [show (1200 : Nat) = 960 + 240 from rfl, xf_add, BitVec.add_assoc, ← BitVec.ofNat_add, show 240 + (i - 240) = i by omega] at this)
      fun c hc ↦ ⟨C2.kept.own.live c (sub2 c (hh c hc)), (own_live C2.start (sub2 c (hh c hc))).1, o c (hh c hc)⟩
    have hps : a.ps.proof ++ bytes = ps.proof ++ bytes := by rw [t2]
    have hpf : (a.ps.proof ++ bytes).length < 2 ^ 32 := by
      rw [hps]
      exact proof_short A.start (A.data.1 ▸ A.call.inputs.bounded) ⟨_, _, A.data.1 ▸ V.blocks.1⟩ run0
    let ta := callArgs a s (ProverAsm.Statement.Transcript.sampled sp).1 b g ⟨duplexed sp, a.ps.proof ++ bytes, [], { a.ps.heap with proof := pv }⟩
    have TC : TableCall rt (S - 2944) σ'' T' pool' wp' tb cell { sc' with lines := _ } ta st'.data := table_call C2 V N2 _ rfl D hP2 (by
        have := ProverAsm.Transcript.X64Tier.sampled_ground sp
        rwa [hdraw] at this) hpf A.call.threads hh (fun c hc hn hB ↦ (List.nodup_append.mp nd1).2.2 c ((hbl c hc).resolve_left hn) c hB rfl) (fun c hc e ↦ hqB c hc (.inl e)) i3 i2
      (by rw [i4]; exact f.word rfl (by decide) G0.point.1) i5 i6
    have hst := tableStart_run run1
    rw [hdraw] at hst
    refine ⟨W, z, ps, a.ps.sponge, σ'', T', pool', wp', _, _, a, s, (ProverAsm.Statement.Transcript.sampled sp).1, duplexed sp, bytes, ta, q, stack, bufs, zb, h1, ?_, A.start, t1, ?_, C2.kept, TC, rfl, callArgs_inputs V _ b g _, fun t ht ↦ ?_,
      ⟨rfl, hps, rfl, i6, fun c hc ↦ sub2 c (hh c hc)⟩, i3, afterBus_mono N2.after sub2, i1.trans i2.symm, _, ownB, b, ?_, N2.after, hh, N2.live, N2.held, N2.sub⟩
    · rw [b2]; exact h2
    · rw [hst, hdraw]
    · have e1 : ta.bufs.getD t default = callBufs a b g t := getD_range _ ht
      have e2 : ta.ts.getD t default = callTable a s (ProverAsm.Statement.Transcript.sampled sp).1 t := getD_range _ ht
      have e3 : (callTable a s (ProverAsm.Statement.Transcript.sampled sp).1 t).cols.length = widthOf t := part_length (V.span ht).2
      rw [e1, e2, e3]
      rfl
    · rw [i2]
      refine inputs_own D fun t ht ↦ ?_
      have h1 := V.span ht
      have h2 := V.blocks.2.2.2
      exact ⟨h1.1, show widthOf t < 2 ^ 64 by omega⟩

#guard_axioms busToTables

end Deployment.C8.Target
