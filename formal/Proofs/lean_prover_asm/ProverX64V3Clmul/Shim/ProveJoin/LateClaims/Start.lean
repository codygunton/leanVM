import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Blocks
import ProverAsm.Heavy

/-!
# The table sumcheck's return

`start`: where `table_sumcheck::prove` has returned to `prove_execution`, the state is a cut (`Cut`), the blocks that the code drops next have the form of the walks (`Dropped`), and what it holds to the Keccak reduction is in the blocks `o1` and in the buffer of the bus's claims (`Held1`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Bus.X64.BodyKit (own_nodup own_live inRange_lt' OwnSame)
open ProverAsm.Commit.X64.Keep (dataBlocks ksAt_same)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.DropGlue (vecFree vecVecFree vecVecReads arrayFree ptrOf)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option maxRecDepth 2000

/-- **The bus's claims `cs` at the word `o` of the frame**, in the buffer `cb` with room for `cap`: the claims' points are in the blocks `own`, which need not have the buffer. -/
structure ClaimsIn (own : List (BitVec 64 × Nat)) (d : DataMem) (p cb : BitVec 64) (cap : Nat) (cs : List LeanVM.Protocol.Verifier.ColumnClaim) : Prop where
  capW : UsizeAt d p cap
  buf : UsizeAt d (off p 8) cb.toNat
  len : UsizeAt d (off p 16) cs.length
  le : cs.length ≤ cap
  ptr : cb ≠ 0 ∧ cb.toNat % 8 = 0
  items : ∀ i (h : i < cs.length), ColumnClaimAt d (off cb (56 * i)) cs[i] ∧ VecHeld own d (off cb (56 * i)) cs[i].point

/-- **The blocks that the code drops first**: those of the twelve `Vec`s of the six inputs, whose array is at `p`; the slices' `sl`; those of the two `Vec`s of virtual columns. -/
structure Dropped [Kraken.Labels] (d : DataMem) (m0 : MachineData) (bs : List (Option (BitVec 64 × Nat))) (p sl ca pa : BitVec 64) (ea : List (Option (BitVec 64 × Nat))) (oa : Option (BitVec 64 × Nat)) (ce pb : BitVec 64)
    (eb : List (Option (BitVec 64 × Nat))) (ob : Option (BitVec 64 × Nat)) : Prop where
  twelve : bs.length = 12
  inputs : ∀ i b, bs[i]? = some b → VecIs d p (inputOff i) b
  slices : ProverAsm.Runtime.WordAt d (fr m0 120) 8 sl.toNat
  first : VecVecIs d m0 1848 ca pa ea oa
  second : VecVecIs d m0 1872 ce pb eb ob

/-- **What the code holds from the table sumcheck's return to the Keccak reduction**, in the state `m` there: the transcript, the commitment, the bus's claims, the tables' claims and the words that live on, in the blocks `o1`. -/
structure Held1 [Kraken.Labels] (x : ProverAsm.Statement.Input) (T : Nat) (mx : MachineData) (v : LateVals) (sp : Sponge) (bytes : List UInt8) (σ : RtState) (own1 o1 : List (BitVec 64 × Nat)) (q : BitVec 64) (stack : List K)
    (bufs : DataBufs) (zb cb : BitVec 64) (cap : Nat) (b : LiveBlocks) (m : MachineData) : Prop where
  run : TablesRun x v sp bytes
  transcript : ∃ h, TranscriptNow o1 σ m.dmem (xf mx 960) ⟨v.sp0, v.ps.proof, [], h⟩ sp bytes ∧ ∀ c ∈ h.blocks, c ∉ h.proof.block 1 → c ∈ o1
  commitment : CommitmentKept o1 T x v.W v.z mx q stack bufs zb m
  claims : ClaimsIn o1 m.dmem (xf mx 480) cb cap v.busClaims
  tables : TableClaimsHeld o1 m.dmem (xf mx 1712) v.chi v.ts
  live : LiveWords own1 [] x v.W v.a mx b m
  stays : ∀ c ∈ (b.spans, 96) :: (b.owners ++ b.layout), c ∈ o1

/-- A `Vec` with elements names its buffer. -/
theorem mem_vecFree {d : DataMem} {p ptr : BitVec 64} {n : Nat} (h : VecAt d p ptr n) (h0 : 0 < n) : ptr ∈ vecFree d p := by
  obtain ⟨cap, h1, h2, -, h4, -⟩ := h
  rw [vecFree_at (ProverAsm.Bus.X64.wordAt_of_usizeAt h1) (ProverAsm.Bus.X64.wordAt_of_usizeAt h2), ite_eq_right (by omega)]
  exact List.mem_singleton.mpr rfl

theorem run_bind {α β γ : Type} {P : Script α} {Q : α → Script β} {f : α → β → γ} {sp s1 s2 : Sponge} {a : α} {b : β} {b1 b2 : List UInt8} (h1 : transcriptRun P sp = some (a, s1, b1)) (h2 : transcriptRun (Q a) s1 = some (b, s2, b2)) :
    transcriptRun (P.bind fun y ↦ (Q y).bind fun c ↦ .ret (f y c)) sp = some (f a b, s2, b1 ++ b2) := by
  rw [ProverAsm.Contract.Bus.transcriptRun_bind, h1, Option.bind_some, ProverAsm.Contract.Bus.transcriptRun_bind, h2]
  simp [transcriptRun]

section
variable {d : DataMem} {bus : List (BitVec 64 × Nat)} {mx : MachineData} {a : BalanceArgs} {s : BusState} {m : MachineData} {pv : TranscriptTier.VecHdr}

/-- **The bus's claims, apart from their buffer and from the transcript's proof**: their points are in other blocks of the bus's result. -/
theorem claims_apart (h : BusHeld bus mx a s m) (ha : ∀ c ∈ bus, ∀ c' ∈ bus, c.1 = c'.1 → c = c') (hp : ∀ c ∈ pv.block 1, c.1 ∈ proofFree m.dmem (xf mx 960)) :
    ∃ cb cap, (cb, 56 * cap) ∈ bus ∧ (cb, 56 * cap) ∉ pv.block 1 ∧ ∀ own : List (BitVec 64 × Nat), (∀ c ∈ bus, c ≠ (cb, 56 * cap) → c ∉ pv.block 1 → c ∈ own) → ClaimsIn own m.dmem (xf mx 480) cb cap (busProofOf a s).claims := by
  obtain ⟨cb, hv, hb, hi⟩ := h.claims
  have h5 : (busProofOf a s).claims.length = 5 := rfl
  have nd := named_nodup h.drops ha
  obtain ⟨cap, v1, v2, v3, v4, v5, v6, v7⟩ := id hv
  obtain ⟨cb', cap', o1, o2, o3⟩ := h.claimsBlock
  obtain rfl := ProverAsm.Contract.Layout.usize_unique v1 o1
  obtain rfl : cb = cb' := BitVec.eq_of_toNat_eq (ProverAsm.Contract.Layout.usize_unique v2 o2)
  have o3 := o3.resolve_left (by omega)
  have fe : busFree m.dmem (xf mx 480) = arrayFree 56 cb 5 (fun p ↦ [0].flatMap fun o ↦ vecFree m.dmem (off p o)) ++ (vecFree m.dmem (xf mx 480) ++
      (vecFree m.dmem (off (xf mx 480) 24) ++ (List.range 3).flatMap fun l ↦ vecsFree 72 [0, 24] m.dmem (off (xf mx 480) (48 + 24 * l)))) := by
    have e1 : ptrOf m.dmem (xf mx 480) 1 = cb := by
      have : ProverAsm.Model.End.fieldOf m.dmem (xf mx 480) 1 = cb.toNat := (ProverAsm.Bus.X64.wordAt_of_usizeAt v2).2
      unfold ptrOf
      rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e2 : ProverAsm.Model.End.fieldOf m.dmem (xf mx 480) 2 = 5 := h5 ▸ (ProverAsm.Bus.X64.wordAt_of_usizeAt v3).2
    unfold busFree
    rw [vecsFree, e1, e2, List.append_assoc, List.append_assoc]
  have mcb : cb ∈ vecFree m.dmem (xf mx 480) := mem_vecFree hv (by omega)
  rw [fe] at nd
  obtain ⟨-, nd2, nd3⟩ := List.nodup_append.mp nd
  obtain ⟨-, -, nd4⟩ := List.nodup_append.mp nd2
  have notP : ∀ c, c.1 ∈ arrayFree 56 cb 5 (fun p ↦ [0].flatMap fun o ↦ vecFree m.dmem (off p o)) ++ (vecFree m.dmem (xf mx 480) ++
      (vecFree m.dmem (off (xf mx 480) 24) ++ (List.range 3).flatMap fun l ↦ vecsFree 72 [0, 24] m.dmem (off (xf mx 480) (48 + 24 * l)))) → c ∉ pv.block 1 := fun c hc hx ↦ nd3 _ (hp c hx) _ hc rfl
  refine ⟨cb, cap, o3, notP _ (List.mem_append_right _ (List.mem_append_left _ mcb)), fun own ho ↦ ⟨v1, v2, v3, v4, ⟨v6, v7⟩, fun i hlt ↦ ?_⟩⟩
  obtain ⟨c1, ptr, c2, c3⟩ := hi i hlt
  refine ⟨c1, ptr, c2, ?_⟩
  by_cases h0 : (busProofOf a s).claims[i].point.length = 0
  · exact .inl (by rw [h0])
  obtain ⟨c, hc, rfl, hn⟩ := c3.resolve_left (by omega)
  have mp : c.1 ∈ arrayFree 56 cb 5 (fun p ↦ [0].flatMap fun o ↦ vecFree m.dmem (off p o)) := by
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (h5 ▸ hlt), List.mem_flatMap.mpr ⟨0, List.mem_singleton.mpr rfl, ?_⟩⟩
    have := mem_vecFree c2.1 (by omega)
    rwa [show off (cb + BitVec.ofNat 64 (56 * i)) 0 = off cb (56 * i) from BitVec.add_zero _]
  exact .inr ⟨c, ho c hc (fun e ↦ nd4 _ mp _ (List.mem_append_left _ mcb) (by rw [e])) (notP c (List.mem_append_left _ mp)), rfl, hn⟩

end

section
variable [Host] {cd : Nat} {x : ProverAsm.Statement.Input} {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {W : Witness} {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState} {sp0 sp : Sponge} {a : BalanceArgs} {s : BusState} {xi : E}
  {bytes : List UInt8} {ta : TableArgs} {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb : BitVec 64}

/-- **The table sumcheck has returned**: the cut, the blocks that the code drops, and what it holds. -/
theorem start {stc st : MachineState} (A : TablesAt cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps sp0 σ' T' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb stc)
    (B : TableBack rt (S - 2944) σ' T' pool' wp' tb cell sc' ta stc.data st) (hI : ∃ unit R buf cap, CallImage proveImageAll σ tb offS S unit R buf cap mx) (hS : 3056 ≤ S) :
    ∃ σ'' lines own1 o1 bs p sl zs ca pa ea oa ce pb eb ob cb cap v sp' bytes' b, Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ'' T' pool' wp' { sc' with lines := lines } own1 0 st.data ∧ st.pc = Host.addrOf (cd + (tableCall + 1)) ∧
      own1.Perm (blocksOf bs ++ (p, 576) :: (sl, zs) :: (blocksOf ea ++ (oa.toList ++ (blocksOf eb ++ (ob.toList ++ (cb, 56 * cap) :: o1))))) ∧ reg st.data .r14 = p ∧
      Dropped st.data.dmem (atEntry mx st.data) bs p sl ca pa ea oa ce pb eb ob ∧ Held1 x T' mx v sp' bytes' σ'' own1 o1 q stack bufs zb cb cap b st.data := by
  obtain ⟨σ'', ownT, chi, sp2, bytes2, back, run2, ⟨hg, pv, hps, hpv⟩, htc, hti, hnm⟩ := B
  obtain ⟨hpc, hret, hstart, hsp, run1, hk, call, hze, hin, -, ⟨t1, t2, t3, t4, t5⟩, hdi, -, h14, rest, bus, b, ⟨inputs, hown, hinp⟩, AB, hh, hl, hbus, hsub⟩ := A
  rw [t4] at hps hnm
  unfold TableArgs.written at back
  rw [hdi, t4] at back
  rw [hdi] at htc hnm
  have C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 stc.data := ⟨hk, hI, hS⟩
  have H := C.home
  have hsubR : ∀ c ∈ rest, c ∈ own := fun c hc ↦ hown ▸ List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  have hpb : ∀ c ∈ ta.ps.proofBlock, c ∈ ta.ps.heap.blocks := fun c hc ↦ List.mem_append_left _ (List.mem_append_left _ hc)
  have same : ∀ {c c' : BitVec 64 × Nat}, c ∈ own → c' ∈ own → ∀ p, InRange c.1 c.2 p → InRange c'.1 c'.2 p → c = c' := fun hc hc' p h h' ↦ ProverAsm.Bus.X64.BodyKit.live_eq C.kept.rt.2.1 (C.kept.own.live _ hc) (C.kept.own.live _ hc') h h'
  have frame : ∀ o < 2888, scratchRet mx S (xf mx o) := fun o ho ↦ by
    have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
    have h4 : (xf mx o).toNat = (rspOf mx).toNat - 2936 + o := H.xgf_nat (o := o) (by omega)
    exact H.stkR.mpr (show (rspOf mx).toNat - S ≤ _ ∧ _ < (rspOf mx).toNat + 8 by omega)
  have inFr : ∀ {o n : Nat} {p : BitVec 64}, o + n ≤ 2888 → InRange (xf mx o) n p → ∃ i, o ≤ i ∧ i < o + n ∧ p = xf mx i := fun {o n p} ho hp ↦ by
    have hp' : (p - xf mx o).toNat < n := hp
    refine ⟨o + (p - xf mx o).toNat, by omega, by omega, ?_⟩
    rw [xf_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hW : ∀ p, InRegions ((xf mx 1712, 24) :: ta.ps.regions (xf mx 960)) p → (∃ o < 2888, p = xf mx o ∧ (1712 ≤ o ∧ o < 1736 ∨ 960 ≤ o ∧ o < 1248)) ∨ InRegions ta.ps.heap.blocks p := fun p ⟨r, hr, hp⟩ ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨i, h1, h2, e⟩ := inFr (show 1712 + 24 ≤ 2888 by decide) hp
      exact .inl ⟨i, by omega, e, .inl ⟨h1, h2⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨i, h1, h2, e⟩ := inFr (show 960 + 288 ≤ 2888 by decide) hp
        exact .inl ⟨i, by omega, e, .inr ⟨h1, h2⟩⟩
      · exact .inr ⟨r, hr, hp⟩
  obtain ⟨lines, C1, hs⟩ := C.back back (fun c hc ↦ t5 c (hpb c hc)) fun p hp ↦ (hW p hp).imp (fun ⟨o, h, e, _⟩ ↦ ⟨o, h, e⟩) fun ⟨r, hr, h⟩ ↦ ⟨r, t5 r hr, h⟩
  have nd := own_nodup C1.start
  have ndO := own_nodup C.start
  -- the held blocks that are not the transcript's are as they were
  have keep : ∀ c ∈ own, c ∉ ta.ps.heap.blocks → ∀ p, InRange c.1 c.2 p → st.data.dmem.get? p = stc.data.dmem.get? p := fun c hc hn p hp ↦ by
    refine hs.blocks c hc (fun h ↦ hn (hpb c h)) p hp fun hx ↦ ?_
    rcases hW p hx with ⟨o, ho, rfl, -⟩ | ⟨r, hr, hp'⟩
    · exact H.stk_blocks (frame o ho) ⟨c, hc, hp⟩
    · exact hn (same hc (t5 r hr) _ hp hp' ▸ hr)
  have fr0 : ∀ o < 2888, (o < 1712 ∨ 1736 ≤ o) → (o < 960 ∨ 1248 ≤ o) → st.data.dmem.get? (xf mx o) = stc.data.dmem.get? (xf mx o) := fun o ho h1 h2 ↦ hs.frame o ho fun hx ↦ by
    rcases hW _ hx with ⟨i, hi, e, h⟩ | ⟨r, hr, hp⟩
    · have e := congrArg BitVec.toNat e
      have e1 : (xf mx o).toNat = (rspOf mx).toNat - 2936 + o := H.xgf_nat (o := o) (by omega)
      have e2 : (xf mx i).toNat = (rspOf mx).toNat - 2936 + i := H.xgf_nat (o := i) (by omega)
      omega
    · exact H.stk_blocks (frame o ho) ⟨r, t5 r hr, hp⟩
  have frw : ∀ o n, o + n ≤ 2888 → (o + n ≤ 1712 ∨ 1736 ≤ o) → (o + n ≤ 960 ∨ 1248 ≤ o) → ∀ i < n, st.data.dmem.get? (xf mx o + BitVec.ofNat 64 i) = stc.data.dmem.get? (xf mx o + BitVec.ofNat 64 i) := fun o n h h1 h2 i hi ↦ by
    rw [← xf_add]
    exact fr0 _ (by omega) (by omega) (by omega)
  have addr : ∀ c ∈ own, ∀ c' ∈ own, c.1 = c'.1 → c = c' := fun c hc c' hc' e ↦ C.addr hc hc' e
  obtain ⟨ha, hnd, hond, hdis⟩ := hl.held
  have inTk : ∀ c ∈ ta.ps.heap.blocks, c ∈ takenLater rest ta.ps.heap bufs q zb mx stc.data := fun c hc ↦ List.mem_append_left _ (List.mem_append_left _ hc)
  have all_keep : ∀ c ∈ b.all a.cols.length, c ∉ ta.ps.heap.blocks := fun c hc h ↦ hdis c (inTk c h) hc
  obtain ⟨⟨e, -, hwit⟩, -⟩ := id hstart
  -- the blocks of the inputs are not the transcript's
  rw [hown] at ndO
  obtain ⟨np, ndO⟩ := List.nodup_cons.mp ndO
  obtain ⟨nI, nR, nIR⟩ := List.nodup_append.mp ndO
  have inp_keep : ∀ c ∈ inputs, c ∉ ta.ps.heap.blocks := fun c hc h ↦ nIR c hc c (hh c h) rfl
  have arr_keep : (reg stc.data .rsi, 6 * tableInputBytes) ∉ ta.ps.heap.blocks := fun h ↦ np (List.mem_append_right _ (hh _ h))
  have hfil : own.filter (· ∉ ta.ps.proofBlock) = (reg stc.data .rsi, 6 * tableInputBytes) :: (inputs ++ rest.filter (· ∉ ta.ps.proofBlock)) := by
    rw [hown, List.filter_cons_of_pos (by simpa using fun h ↦ arr_keep (hpb _ h)), List.filter_append, List.filter_eq_self.mpr fun c hc ↦ by simpa using fun h ↦ inp_keep c hc (hpb _ h)]
  have nd' := nd
  rw [hfil] at nd'
  have e1 : ((reg stc.data .rsi, 6 * tableInputBytes) :: (inputs ++ rest.filter (· ∉ ta.ps.proofBlock))) ++ ownT = (reg stc.data .rsi, 6 * tableInputBytes) :: (inputs ++ (rest.filter (· ∉ ta.ps.proofBlock) ++ ownT)) := by
    rw [List.cons_append, List.append_assoc]
  rw [e1] at nd'
  obtain ⟨-, nd'⟩ := List.nodup_cons.mp nd'
  obtain ⟨-, ndR, -⟩ := List.nodup_append.mp nd'
  have inF : ∀ c ∈ rest, c ∉ ta.ps.proofBlock → c ∈ rest.filter (· ∉ ta.ps.proofBlock) := fun c hc h ↦ List.mem_filter.mpr ⟨hc, by simpa using h⟩
  -- the bus's claims
  have proofN : ∀ c ∈ ta.ps.heap.proof.block 1, c.1 ∈ proofFree stc.data.dmem (xf mx 960) := fun c hc ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hP, -⟩, -⟩ := id call.pre
    rw [t4] at hP
    obtain ⟨-, ⟨⟨w1, w2, -, -⟩, -⟩, -⟩ := hP
    unfold TranscriptTier.VecHdr.block at hc
    split at hc
    · exact absurd hc List.not_mem_nil
    rename_i hcap
    unfold proofFree
    rw [vecFree_at w1 w2, ite_eq_right (show ¬ ta.ps.heap.proof.cap.toNat = 0 from fun e ↦ hcap (BitVec.eq_of_toNat_eq e))]
    exact List.mem_singleton.mpr (congrArg Prod.fst (List.mem_singleton.mp hc))
  obtain ⟨cb, cap, cm1, cm2, cm3⟩ := claims_apart hbus (fun c hc c' hc' e ↦ addr c (hsubR c (hsub c hc).1) c' (hsubR c' (hsub c' hc').1) e) proofN
  have cmr := hsub _ cm1
  have cmk : (cb, 56 * cap) ∉ ta.ps.heap.blocks := fun h ↦ cm2 (cmr.2.2 (inTk _ h))
  -- the blocks that go, and the others
  have hsl : (b.slices, 16 * a.cols.length) ∈ b.all a.cols.length := List.mem_cons_of_mem _ List.mem_cons_self
  have hco : ∀ c ∈ b.columns, c ∈ b.all a.cols.length := fun c hc ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hc)))
  obtain ⟨nsp, hnd1⟩ := List.nodup_cons.mp hnd
  obtain ⟨nsl, hnd2⟩ := List.nodup_cons.mp hnd1
  obtain ⟨hnd3, ncl, hnd4⟩ := List.nodup_append.mp hnd2
  obtain ⟨nco0, nco, hnd5⟩ := List.nodup_append.mp hnd3
  set L0 : List (BitVec 64 × Nat) := (b.slices, 16 * a.cols.length) :: (b.columns ++ [(cb, 56 * cap)]) with hL0
  have L0all : ∀ c ∈ L0, c ∈ b.all a.cols.length ∨ c = (cb, 56 * cap) := fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact .inl hsl
    · exact (List.mem_append.mp hc).imp (hco c) List.mem_singleton.mp
  have L0n : L0.Nodup := by
    refine List.nodup_cons.mpr ⟨fun h ↦ ?_, List.nodup_append.mpr ⟨nco, List.nodup_singleton _, fun c hc c' hc' e ↦ ?_⟩⟩
    · rcases List.mem_append.mp h with h | h
      · exact nsl (List.mem_append_left _ (List.mem_append_right _ h))
      · exact cmr.2.1 (List.mem_singleton.mp h ▸ hsl)
    · subst e
      exact cmr.2.1 (List.mem_singleton.mp hc' ▸ hco _ hc)
  set R : List (BitVec 64 × Nat) := rest.filter (· ∉ ta.ps.proofBlock) ++ ownT with hR
  have L0R : ∀ c ∈ L0, c ∈ rest.filter (· ∉ ta.ps.proofBlock) := fun c hc ↦ by
    rcases L0all c hc with h | rfl
    · exact inF c (ha c h) fun h' ↦ all_keep c h (hpb c h')
    · exact inF _ cmr.1 cm2
  have pR := perm_rest ndR L0n fun c hc ↦ List.mem_append_left _ (L0R c hc)
  set o1 : List (BitVec 64 × Nat) := R.filter (· ∉ L0) with ho1
  have in1 : ∀ c ∈ R, c ∉ L0 → c ∈ o1 := fun c hc h ↦ List.mem_filter.mpr ⟨hc, by simpa using h⟩
  have inT : ∀ c ∈ ownT, c ∈ o1 := fun c hc ↦ in1 c (List.mem_append_right _ hc) fun h ↦ (List.nodup_append.mp ndR).2.2 c (L0R c h) c hc rfl
  have R1 : ∀ c ∈ R, c ∈ own.filter (· ∉ ta.ps.proofBlock) ++ ownT := fun c hc ↦ by
    rw [hfil, e1]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  have sub1 : ∀ c ∈ o1, c ∈ own.filter (· ∉ ta.ps.proofBlock) ++ ownT := fun c hc ↦ R1 c (List.mem_filter.mp hc).1
  -- what the opening takes stays
  have later : ∀ c ∈ rest, c ∈ takenLater rest ta.ps.heap bufs q zb mx stc.data → c ∉ ta.ps.proofBlock → c ∈ o1 := fun c hc ht hn ↦ in1 c (List.mem_append_left _ (inF c hc hn)) fun h ↦ by
    rcases L0all c h with h | rfl
    · exact hdis c ht h
    · exact cm2 (cmr.2.2 ht)
  obtain ⟨hond1, hond2, hond3⟩ := List.nodup_append.mp hond
  obtain ⟨hond4, -, hond5⟩ := List.nodup_append.mp hond1
  have notHeap : ∀ c ∈ rest, c ∈ dataBlocks bufs stc.data.dmem (xf mx 2192) ∨ c.1 = q ∨ c.1 = zb → c ∉ ta.ps.heap.blocks := fun c hc h hx ↦ by
    rcases h with h | h
    · exact hond5 c hx c h rfl
    · exact hond3 c (List.mem_append_left _ hx) c (List.mem_filter.mpr ⟨hc, by simpa using h⟩) rfl
  obtain ⟨cm, -⟩ := commitment_keep AB.commitment (own' := o1) (frw 1824 24 (by decide) (by decide) (by decide)) (frw 2192 240 (by decide) (by decide) (by decide)) fun c hc h ↦
    ⟨later c hc (h.elim (fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)) fun h ↦ List.mem_append_right _ (List.mem_filter.mpr ⟨hc, by simpa using h⟩)) fun h' ↦ notHeap c hc h (hpb c h'), keep c (hsubR c hc) (notHeap c hc h)⟩
  -- the columns
  have cols1 : ∀ i (h : i < a.cols.length), KsAt st.data.dmem (a.colBufs.getD i 0) a.cols[i] := fun i hi ↦ by
    obtain ⟨c1, c2⟩ := col_at AB.views AB.data.2 AB.commitment hwit hi
    have el : a.cols.getD i [] = a.cols[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [el] at c1 c2
    refine ksAt_same (el ▸ AB.columns i hi) fun j hj ↦ ?_
    cases hp : W.layout.placements.getD i none with
    | none =>
      rcases c2 hp with h0 | ⟨c, hc, e, hn⟩
      · omega
      · obtain ⟨⟨n, hm⟩, -⟩ := hl.virtual i hi hp
        have hm' := hco _ hm
        have ec := addr c (hsubR c hc) _ (hsubR _ (ha _ hm')) e
        rw [← e]
        exact keep c (hsubR c hc) (ec ▸ all_keep _ hm') _ (inRange_lt' (by omega))
    | some p =>
      obtain ⟨c, hc, hq, e1, e2, e3⟩ := c1 p hp
      rw [e1, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact keep c (hsubR c hc) (notHeap c hc (.inr (.inl hq))) _ (inRange_lt' (by omega))
  have hl1 : LiveWords (own.filter (· ∉ ta.ps.proofBlock) ++ ownT) [] x W a mx b st.data := by
    refine liveWords_keep hl (fun r hr i hi ↦ ?_) (fun c hc ↦ keep c (hsubR c (ha c hc)) (all_keep c hc)) cols1 (fun c hc ↦ R1 c (List.mem_append_left _ (inF c (ha c hc) fun h ↦ all_keep c hc (hpb c h)))) .nil fun c hc ↦ absurd hc List.not_mem_nil
    have h : ∀ r ∈ liveFrame, r.1 + r.2 ≤ 2888 ∧ (r.1 + r.2 ≤ 1712 ∨ 1736 ≤ r.1) ∧ (r.1 + r.2 ≤ 960 ∨ 1248 ≤ r.1) := by decide
    obtain ⟨h1, h2, h3⟩ := h r hr
    rw [xf_add]
    exact frw r.1 r.2 h1 h2 h3 i hi
  -- the form of the walks
  have live1 := fun c hc ↦ own_live C1.start (b := c) hc
  have harr : (reg stc.data .rsi, 576) ∈ own.filter (· ∉ ta.ps.proofBlock) ++ ownT := by rw [hfil]; exact List.mem_cons_self
  have harr0 : (reg stc.data .rsi, 576) ∈ own := by rw [hown]; exact List.mem_cons_self
  have asame : ∀ i < 576, st.data.dmem.get? (reg stc.data .rsi + BitVec.ofNat 64 i) = stc.data.dmem.get? (reg stc.data .rsi + BitVec.ofNat 64 i) := fun i hi ↦ keep _ harr0 arr_keep _ (inRange_lt' hi)
  obtain ⟨bs, b1, b2, b3⟩ := inputs_split (d := st.data.dmem) (p := reg stc.data .rsi) (l := inputs) (fun i hi ↦ (live1 _ harr).1 i hi) (hinp.trans (List.flatMap_congr fun t ht ↦ by
    have ht := List.mem_range.mp ht
    have hs : ∀ o, o + 16 ≤ 576 → vecFree stc.data.dmem (off (reg stc.data .rsi) o) = vecFree st.data.dmem (off (reg stc.data .rsi) o) := fun o ho ↦ (ProverX64V3Clmul.Shim.StartK.vecFree_congr fun i hi ↦ by
      rw [off_add]; exact asame _ (by omega)).symm
    rw [hs _ (by show 96 * t + 16 ≤ 576; omega), hs _ (by show 96 * t + 24 + 16 ≤ 576; omega)]))
  obtain ⟨c1, c2, c3, c4⟩ := hl1.columns
  obtain ⟨colA, colB, ecol, cA, cB⟩ := List.map_eq_append_iff.mp c1
  have colM : ∀ c ∈ b.columns, c ∈ own.filter (· ∉ ta.ps.proofBlock) ++ ownT := fun c hc ↦ hl1.held.1 c (hco c hc)
  have reads : ∀ o, ∀ r ∈ vecVecReads st.data.dmem (fr (atEntry mx st.data) o), (∃ c ∈ b.columns, Shim.Drop.Within r.1 r.2 c.1 c.2) → ∃ c : BitVec 64 × Nat, Shim.Drop.Within r.1 r.2 c.1 c.2 ∧ (∀ i < c.2, (st.data.dmem.get? (c.1 + BitVec.ofNat 64 i)).isSome) ∧
      ∀ z, (r.1, z) ∈ b.columns → c = (r.1, z) := fun o r hr ⟨c, hc, hw⟩ ↦ by
    refine ⟨c, hw, (live1 c (colM c hc)).1, fun z hz ↦ ?_⟩
    have h0 : 0 < r.2 := by
      unfold vecVecReads at hr
      split at hr
      · exact absurd hr List.not_mem_nil
      · rw [List.mem_singleton.mp hr]; show 0 < 24 * _; omega
    refine ProverAsm.Bus.X64.BodyKit.own_eq C1.start (colM c hc) (colM _ hz) (q := r.1) ((ProverX64V3Clmul.Runtime.inRange_iff (live1 c (colM c hc)).2.1).mpr (by obtain ⟨h1, h2⟩ := hw; omega)) ?_
    exact ProverAsm.Runtime.inRange_self (a := r.1) (live1 _ (colM _ hz)).2.2.2.2.1
  have fmap : ∀ o < 2888, (st.data.dmem.get? (fr (atEntry mx st.data) o)).isSome := fun o ho ↦ C1.start.stk_map C1.home (C1.home.xslot_stk (by omega))
  obtain ⟨ca, pa, ea, oa, V1, eA⟩ := columns_split (m0 := atEntry mx st.data) (o := 1848) (l := colA) (fun i hi ↦ fmap _ (by omega)) cA c2 fun r hr ↦ by
    obtain ⟨c, h1, h2, h3⟩ := reads 1848 r hr (c4 r (List.mem_append_left _ hr))
    exact ⟨c, h1, h2, fun z hz ↦ h3 z (ecol ▸ List.mem_append_left _ hz)⟩
  obtain ⟨ce, pb, eb, ob, V2, eB⟩ := columns_split (m0 := atEntry mx st.data) (o := 1872) (l := colB) (fun i hi ↦ fmap _ (by omega)) cB c3 fun r hr ↦ by
    obtain ⟨c, h1, h2, h3⟩ := reads 1872 r hr (c4 r (List.mem_append_right _ hr))
    exact ⟨c, h1, h2, fun z hz ↦ h3 z (ecol ▸ List.mem_append_right _ hz)⟩
  have v5 : (busProofOf a s).claims.length = 5 := rfl
  have R0 := run_bind (f := fun (y : BusState × E) c ↦ (y, c)) (Q := fun y ↦ tableSumcheckA y.1.point ta.ts) run1 (by rw [← hze, ← t1]; exact run2)
  refine ⟨σ'', lines, own.filter (· ∉ ta.ps.proofBlock) ++ ownT, o1, bs, reg stc.data .rsi, b.slices, 16 * a.cols.length, ca, pa, ea, oa, ce, pb, eb, ob, cb, cap, ⟨W, z, ps, sp0, a, s, xi, chi, ta.ts⟩, sp2, bytes ++ bytes2, b, C1, back.pc.trans hret, ?_,
    (back.saved .r14 rfl).trans h14, ⟨b1, b3, hl1.slices.1, V1, V2⟩, ?_⟩
  · rw [hfil, e1, b2]
    refine List.perm_middle.symm.trans (List.Perm.append_left _ (List.Perm.cons _ (pR.trans (List.Perm.of_eq ?_))))
    rw [hL0, ecol, eA, eB]
    simp only [List.cons_append, List.append_assoc, List.nil_append]
  · refine ⟨⟨hstart, hsp, AB.data, hin, R0⟩, ⟨{ ta.ps.heap with proof := pv }, ⟨hg, pv, ?_, fun c hc ↦ inT c (hpv c hc)⟩, fun c hc hn ↦ ?_⟩, cm, ?_, ?_, hl1, fun c hc ↦ ?_⟩
    · rw [t2, t3, List.append_assoc] at hps
      exact hps
    · have hc' : c ∈ ta.ps.heap.openings.block TranscriptTier.vecSize ++ ta.ps.heap.slots.flatMap (·.block 1) := by
        unfold TranscriptTier.PsHeap.blocks at hc
        rw [List.append_assoc] at hc
        exact (List.mem_append.mp hc).resolve_left hn
      have hh' : c ∈ ta.ps.heap.blocks := by unfold TranscriptTier.PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hc'
      refine later c (hh c hh') (inTk c hh') fun h ↦ ?_
      unfold TranscriptTier.PsHeap.blocks at hond4
      rw [List.append_assoc] at hond4
      exact (List.nodup_append.mp hond4).2.2 c h c hc' rfl
    · -- the claims, as they were
      have Q := cm3 (bus.filter fun c ↦ c ≠ (cb, 56 * cap) ∧ c ∉ ta.ps.heap.proof.block 1) fun c hc h1 h2 ↦ List.mem_filter.mpr ⟨hc, by simp [h1, h2]⟩
      have pts : ∀ c ∈ bus.filter fun c ↦ c ≠ (cb, 56 * cap) ∧ c ∉ ta.ps.heap.proof.block 1, c ∈ o1 ∧ ∀ p, InRange c.1 c.2 p → st.data.dmem.get? p = stc.data.dmem.get? p := fun c hc ↦ by
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
        obtain ⟨h2, h3⟩ : c ≠ (cb, 56 * cap) ∧ c ∉ ta.ps.heap.proof.block 1 := by simpa using h2
        obtain ⟨h4, h5, h6⟩ := hsub c h1
        refine ⟨in1 c (List.mem_append_left _ (inF c h4 h3)) fun h ↦ (L0all c h).elim h5 h2, keep c (hsubR c h4) fun h ↦ h3 (h6 (inTk c h))⟩
      have U : ∀ {o v : Nat}, o + 8 ≤ 24 → UsizeAt stc.data.dmem (off (xf mx 480) o) v → UsizeAt st.data.dmem (off (xf mx 480) o) v := fun {o v} ho hu ↦ ProverAsm.Commit.X64.Keep.usize_copy hu fun i hi ↦ by
        rw [off_add]; exact frw 480 24 (by decide) (by decide) (by decide) _ (by omega)
      have bsame := keep _ (hsubR _ cmr.1) cmk
      refine ⟨ProverAsm.Commit.X64.Keep.usize_copy Q.capW fun i hi ↦ frw 480 24 (by decide) (by decide) (by decide) i (by omega), U (by decide) Q.buf, U (by decide) Q.len, Q.le, Q.ptr, fun i hi ↦ ?_⟩
      have hle : 5 ≤ cap := Q.le
      have hi5 : i < 5 := hi
      have B56 : ∀ {o n : Nat}, o + n ≤ 56 → ∀ j < n, st.data.dmem.get? (off (off cb (56 * i)) o + BitVec.ofNat 64 j) = stc.data.dmem.get? (off (off cb (56 * i)) o + BitVec.ofNat 64 j) := fun {o n} h j hj ↦ by
        rw [off_add, off_add]
        exact bsame _ (inRange_lt' (by simp only; omega))
      obtain ⟨⟨c1, c2, c3⟩, c4⟩ := Q.items i hi
      have V := vecHeld_keep c4 (own' := o1) (fun c hc ↦ (pts c hc).2) (fun c hc ↦ (pts c hc).1) fun j hj ↦ by
        have := B56 (o := 0) (n := 24) (by decide) j hj
        rwa [show off (off cb (56 * i)) 0 = off cb (56 * i) from BitVec.add_zero _] at this
      exact ⟨⟨let ⟨c, h, _⟩ := V; ⟨c, h⟩, ProverAsm.Commit.X64.Keep.usize_copy c2 (B56 (by decide)), value_keep c3 (B56 (by decide))⟩, V⟩
    · obtain ⟨tb0, h1, h2, h3⟩ := htc
      exact ⟨tb0, h1, held_sub h2 inT, fun i hi ↦ ⟨vecHeld_keep (h3 i hi).1 (fun _ _ _ _ ↦ rfl) inT fun _ _ ↦ rfl, vecHeld_keep (h3 i hi).2 (fun _ _ _ _ ↦ rfl) inT fun _ _ ↦ rfl⟩⟩
    · have hm : c ∈ b.all a.cols.length := by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
          rcases List.mem_append.mp hc with hc | hc
          · exact List.mem_append_left _ (List.mem_append_left _ hc)
          · exact List.mem_append_right _ hc
      refine in1 c (List.mem_append_left _ (inF c (ha c hm) fun h ↦ all_keep c hm (hpb c h))) fun h ↦ ?_
      rcases List.mem_cons.mp h with rfl | h
      · rcases List.mem_cons.mp hc with h' | hc
        · exact nsp (h' ▸ List.mem_cons_self)
        · refine nsl ?_
          rcases List.mem_append.mp hc with hc | hc
          · exact List.mem_append_left _ (List.mem_append_left _ hc)
          · exact List.mem_append_right _ hc
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact nsp (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ h)))
          · rcases List.mem_append.mp hc with hc | hc
            · exact hnd5 c hc c h rfl
            · exact hnd4 c (List.mem_append_right _ h) c hc rfl
        · exact cmr.2.1 (List.mem_singleton.mp h ▸ hm)

end

#guard_axioms start

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
