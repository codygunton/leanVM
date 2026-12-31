module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.ReadyPlan
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Moved
public import ProverX64V3Clmul.Execute.ExecOnce.PostCut
public import ProverX64V3Clmul.Execute.ExecOnce.PartsShared
import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Facts
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch in the walk (244 to 381)

The walk's runtime owns the shared memory (`plainRt rt Sh'`). At 244 the proof takes the real runtime out of it, runs the dispatch there (`plan_381`), and gives it back
(`moved_back`).

- `real_of_walk`: the real runtime at a point of the walk; `realAt_of_walk`: with the image, `RealAt`;
- `EoDone`: what the dispatch leaves of the events' and the table's blocks, for the walk past 381;
- **`dispatch_381_of`**: the dispatch for a shared memory with `PoolOf W`;
- **`dispatch_381`**, **`planDispatchP`**: the interface `PlanDispatchP` of the parts' loop, and `TOPOLOGY` at 381.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Execute (RHint numberTask)
open ProverX64V3Clmul.DispKit (PoolEndsOf)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK)

@[expose] public section

/-- **The image at the call of `execute_once`**, at the runtime's state `σe`: its fixed bytes are none of the walk's runtime at the entry, and in none of its live blocks. -/
structure EoImage [Kraken.Labels] (c : Call) (tb : BitVec 64) (off : Nat) (σe : RtState) : Prop where
  here : ImageHere proveImage (c.S + frameSize) σe tb off c.m0
  fixed : ∀ q, InRegions proveImage.fixed q → ¬ c.σ.own q ∧ ∀ b ∈ c.σ.live, ¬ InRange b.1 b.2 q

/-- **The events' slots, the table and their blocks `E` past the dispatch**, with the ghosts. -/
structure EoDone (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat) (g : Nat → BitVec 64) (E : List Region) (d : DataMem) : Prop where
  blocks : ∃ bl, E = evBlk hs.length g ++ bl ∧ TabBlk nc g bl
  ev : EventsOk c nc hs ctrl N d (g 34) hs.length
  at' : AtOk d (g 32) nc (hmFold nc hs hs.length).1
  mf : c.mf < ProverAsm.Model.Execute.maxCells
  none : ¬ c.GivenTwice
  g31 : g 31 = BitVec.ofNat 64 nc
  g30 : g 30 = BitVec.ofNat 64 c.mf
  g36 : g 36 = BitVec.ofNat 64 (max c.mf 2)
  g33 : g 33 = BitVec.ofNat 64 hs.length
  g45 : g 45 = BitVec.ofNat 64 hs.length
  cap : (hs = [] ∧ g 34 = 8#64 ∧ g 35 = 0#64) ∨ (hs ≠ [] ∧ g 35 = BitVec.ofNat 64 hs.length)
  evTab : hs ≠ [] → EvTab nc hs.length g
  chTab : ChTab nc (eoTasks hs) g

/-- What the walk knows of the memory past the dispatch: `EoDone` and the parts. -/
def EoMem (R : BitVec 64 → Prop) (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat) (g : Nat → BitVec 64) (E : List Region) (ph : Nat → PartHdr)
    (d : DataMem) : Prop :=
  EoDone c nc hs ctrl N g E d ∧ ∀ t < eoTasks hs, PartAt d (g 48 + BitVec.ofNat 64 (56 * t)) (ph t) (eoPart nc hs t) ∧ PartNamesIn R d (ph t) (eoPart nc hs t).1

end

public section

/-! ## The real runtime at 244 -/

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb : BitVec 64} {off : Nat} {Sh Sh' : Shared} {r σ' σe : RtState} {H Hq : BitVec 64 → Prop} {d : MachineData} {L : List Region}
  {q : BitVec 64}

/-- **The real runtime under the walk's one.** -/
theorem real_of_walk (h : RtAt (plainRt rt Sh') σ' d.dmem) : ∃ r Hq, σ' = plainView r Hq ∧ RtAt rt r d.dmem ∧ Sh'.At r d.dmem Hq := by
  obtain ⟨⟨r, Hq, d₁, rfl, h2, h3, ⟨hs, hx⟩, hag⟩, h4, h6⟩ := h
  have hla : LiveApart r d.dmem := by
    refine ⟨h3.1, h3.2.1, fun b hb ↦ ⟨fun i hi ↦ ?_, (h3.2.2 b hb).2⟩⟩
    by_cases hm : Meets Hq b
    · rw [hag _ (.inr (.inl (.inr ⟨b, hb, hm, inRange_add hi⟩)))]
      exact (h3.2.2 b hb).1 i hi
    · exact (h4.2.2 b (mem_view.mpr ⟨hb, hm⟩)).1 i hi
  refine ⟨r, Hq, rfl, ⟨rt.inv_frame r d₁ _ h2 fun p hp ↦ hag p (.inl hp), hla, fun l hl ↦ ⟨(h6.1 l hl).1, (h6.1 l hl).2.1, fun i hi ho ↦ (h6.1 l hl).2.2 i hi (.inl ho)⟩, fun b hb ↦ ?_,
    h6.2.2⟩, Sh'.step hs ⟨rfl, rfl⟩ hla (fun p hp ↦ hag p (.inr (.inl (.inl hp)))) (fun p hp ↦ (Sh'.off hs p hp).2.1) (fun _ hb _ ↦ hb) fun _ hb ↦ .inl hb⟩
  by_cases hm : Meets Hq b
  · exact fun l hl i hi hin ↦ (h6.1 l hl).2.2 i hi (.inr (.inl (.inr ⟨b, hb, hm, hin⟩)))
  · exact h6.2.1 b (mem_view.mpr ⟨hb, hm⟩)

/-- **The real runtime, the shared memory and the image at a point of the walk.** -/
theorem realAt_of_walk (he : Entry c) (hI : EoImage c tb off σe) (hrt : c.fr.RtNow (plainView r Hq) L d) (hk : c.fr.Keeps d) (hrt0 : RtAt rt r d.dmem) (hs' : Sh'.At r d.dmem Hq)
    (hs : Sh.At r d.dmem H) (hsub : ∀ q, H q → Hq q) (hX : ∀ q, InRegions (proveImage.writable ++ proveImage.cells tb) q → Hq q ∧ ∀ b ∈ r.live, ¬ InRange b.1 b.2 q)
    (hsame : ∀ q, InRegions proveImage.fixed q → d.dmem.get? q = c.m0.dmem.get? q) : RealAt rt c tb off Sh r H d.dmem := by
  have stk : ∀ q, OnStk c q → ¬ c.fr.Heapish q := fun q hq hx ↦ he.ok.not_scratchRet_of_heapish hx hq
  have keep : ∀ q, (c.m0.dmem.get? q).isSome → ¬ c.σ.own q → (d.dmem.get? q).isSome := fun q h1 h2 ↦
    hk.getRt h2 h1
  have own : ∀ q, r.own q → c.fr.Heapish q := fun q hq ↦ hrt.own q (.inl hq)
  have key : ∀ g ∈ imageRegions proveImage tb, ∀ q, InRange g.1 g.2 q → (d.dmem.get? q).isSome ∧ ¬ r.own q ∧ ∀ b ∈ r.live, ¬ InRange b.1 b.2 q := fun g hg q hq ↦ by
    have hf : InRegions proveImage.fixed q ∨ InRegions (proveImage.writable ++ proveImage.cells tb) q := by
      rcases List.mem_append.1 hg with hg | hg
      · rcases List.mem_append.1 hg with hg | hg
        · exact .inl ⟨g, hg, hq⟩
        · exact .inr ⟨g, List.mem_append_left _ hg, hq⟩
      · exact .inr ⟨g, List.mem_append_right _ hg, hq⟩
    rcases hf with hf | hf
    swap
    · obtain ⟨h1, h2⟩ := hX q hf
      obtain ⟨h3, h4, -⟩ := Sh'.off hs' q h1
      exact ⟨h3, h4, h2⟩
    obtain ⟨h1, h2⟩ := hI.fixed q hf
    have hm := BarFix.mapped (hI.here.image g hg).1 hq
    have hn : ¬ c.fr.Heapish q := fun hx ↦ hx.elim h1 fun hx ↦ isNone_absurd hm hx
    refine ⟨keep q hm h1, fun hx ↦ hn (own q hx), fun b hb hin ↦ ?_⟩
    by_cases hx : Meets Hq b
    · exact hn (hrt.own q (.inr (.inl (.inr ⟨b, hb, hx, hin⟩))))
    · rcases (hrt.live b).1 (mem_view.2 ⟨hb, hx⟩) with hb | hb
      · obtain ⟨i, hi, rfl⟩ := range_exists hin
        exact hn (hrt.heapish hb i hi)
      · exact h2 b hb hin
  have same : ∀ g ∈ proveImage.fixed, ∀ q, InRange g.1 g.2 q → d.dmem.get? q = c.m0.dmem.get? q := fun g hg q hq ↦ hsame q ⟨g, hg, hq⟩
  refine ⟨hrt0, hs, fun q hq ↦ ⟨?_, fun hx ↦ stk q hq (own q hx), fun hx ↦ stk q hq (hrt.own q (.inr (.inl (.inl (hsub q hx))))), fun l hl i hi hin ↦ ?_⟩,
    ⟨hI.here.sub, hI.here.link, hI.here.file.of_same same, hI.here.loader.of_same (m' := { c.m0 with dmem := d.dmem }) same,
      fun g hg ↦ ⟨fun i hi ↦ (key g hg _ (inRange_add hi)).1, fun q hq ↦ (key g hg q hq).2⟩, hI.here.hole.of_kept (m' := { c.m0 with dmem := d.dmem }) hrt.hole, hI.here.stk⟩⟩
  · have hm : (c.m0.dmem.get? q).isSome := BarFix.mapped he.ok.1.2.2 hq
    exact keep q hm fun hx ↦ stk q hq (.inl hx)
  · have e : gotAddr l + BitVec.ofNat 64 i = q := by
      obtain ⟨j, hj, e⟩ := range_exists hin
      obtain rfl : j = 0 := by omega
      rw [e]
      exact BitVec.add_zero q
    exact he.ok.2.2.2.2.2 l hl i hi (e ▸ hq)

end

/-! ## The state at 381 -/

section
variable {c : Call} {nc N : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {g : Nat → BitVec 64} {R : BitVec 64 → Prop} {E bl : List Region} {ph : Nat → PartHdr}

/-- **`EoDone` reads its blocks only.** -/
theorem eoDone_held : HeldM c E (EoDone c nc hs ctrl N g E) := fun d d' hag h ↦ by
  obtain ⟨bl, he, ht⟩ := h.blocks
  refine { h with ev := h.ev.of_agree fun j hj ↦ ?_, at' := h.at'.of_agree fun j hj ↦ ?_ }
  · refine hag _ (.inl ⟨(g 34, 32 * hs.length), ?_, inRange_add hj⟩)
    rw [he, evBlk, ite_eq_right (by omega)]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  · refine hag _ (.inl ⟨(g 32, 4 * nc), ?_, inRange_add hj⟩)
    rw [he]
    rcases ht with ⟨h0, -⟩ | ⟨-, rfl⟩
    · omega
    · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **`EoMem` reads its blocks and the program's bytes only.** -/
theorem eoMem_held (hR : ReadsOff c R) (hRm : ∀ q, R q → (c.m0.dmem.get? q).isSome) (hE : ∀ b ∈ E, b ∈ bl) (hsl : eoTasks hs ≠ 0 → (g 48, 56 * eoTasks hs) ∈ bl)
    (hsn : NoWrap (g 48) (56 * eoTasks hs)) (hph : ∀ t < eoTasks hs, ∀ b ∈ (ph t).blocks, b ∈ bl ∧ NoWrap b.1 b.2) : HeldM c bl (EoMem R c nc hs ctrl N g E ph) := fun d d' hag ⟨h1, h2⟩ ↦ by
  refine ⟨eoDone_held d d' (fun a ha ↦ hag a (ha.mono hE)) h1, fun t ht ↦ ?_⟩
  refine Closure.PartIn.agree (N := R) (h2 t ht) (fun b hb ↦ (hph t ht b hb).2) (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun q ⟨b, hb, hq⟩ ↦ hag q (.inl ⟨b, (hph t ht b hb).1, hq⟩)
  · refine hag q (.inl ⟨_, hsl (by omega), ?_⟩)
    have := (g 48).isLt
    unfold NoWrap at hsn
    exact Next.inRange_sub hq (by omega) (by omega)
  · have hx : ∀ i < 1, q + BitVec.ofNat 64 i = q := fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact BitVec.add_zero q
    refine hag q (.inr ⟨q, 1, hR.area (fun i hi ↦ by rw [hx i hi]; exact hRm q hq) (by unfold NoWrap; have := q.isLt; omega) (by decide) (fun i hi ↦ by rw [hx i hi]; exact hq), ?_⟩)
    exact ProverAsm.Runtime.inRange_self Nat.one_pos

end

section
variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat} {tb cell : BitVec 64} {off Sd St Sp : Nat}
  {σs σe : RtState} {ms : MachineData} {R : BitVec 64 → Prop} {Sh' : Shared} {g : Nat → BitVec 64} {st : MachineState}

/-- **`dispatch_381_at` for a shared memory with `PoolOf W`** (`hp0`: it says so at each state): it holds at 381 too, if a new pool is in `W` (`hW`). `hlink`: the link takes only steps to a memory with `PoolOf W`. -/
theorem dispatch_381_of (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hl : EoLabRo c) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    {Stp Cs : MachineState → Prop} {w : DataMem} {W : BitVec 64 → Prop} (hW : PoolUninit ms.dmem → PoolEndsOf W Stp rt tb off) (hp0 : ∀ r Hq d, Sh'.At r d Hq → PoolOf W d) (hset : StartStopsAt ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms w) (hw : ∀ r Hq d, Sh'.At r d Hq → TopoCold d → TopoCold w) (hcs : ∀ st, Cs st → Stp st) (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off) (hf : c.fr.rt = plainRt rt Sh') (hI : EoImage c tb off σe)
    (hR : ReadsOff c R) (hRm : ∀ q, R q → (c.m0.dmem.get? q).isSome) (hRg : ∀ q, R q → GotApart q 1) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N)
    (hcnt : (hs.flatMap (·.2)).length < 2 ^ 32) (hro : EoPlanRo c) (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk Cs)
    (hd : DrainSpecMachine rt Sd cell off) (hL : LoneLib rt tb) (hcl : ∀ tb', ClosFn rt Sd tb' Cs)
    (hlink : ∀ r Hq L d, c.fr.RtNow (plainView r Hq) L d → c.fr.Keeps d → Sh'.At r d.dmem Hq →
      HeldLinkOf (PoolOf W) Sh' (readyVocab tb cell off σs ms) rt (InRegions (proveImage.writable ++ proveImage.cells tb)) r d Hq)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ bl E ph, PlanParts R c nc hs (EoMem R c nc hs ctrl N (postG g) E ph) (fun _ ↦ False) bl (postG g) E
      (EoDone c nc hs ctrl N (postG g) E) ph ∧ PlanDone k c nc hs (EoMem R c nc hs ctrl N (postG g) E ph) (fun _ ↦ False) bl (postG g) st' ∧
        ∃ T < 2 ^ 64, TopologyAt T st'.data.dmem) st := by
  have hP : PTls c nc hs ctrl N tb g st.data := hA.p
  have hk : c.fr.Keeps st.data := hA.kept
  obtain ⟨σ', bl, hrt, htab⟩ := hP.rt
  obtain ⟨r, Hq, rfl, hrt0, hs'⟩ := real_of_walk (rt := rt) (Sh' := Sh') (hf ▸ hrt.at')
  obtain ⟨hX, H, hsV, hsub, hstep⟩ := hlink r Hq _ st.data hrt hk hs'
  have hHq : ∀ q, H q → Hq q := fun q hq ↦ hsub q (.inl hq)
  have fixed_same : ∀ q, InRegions proveImage.fixed q → st.data.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ by
    obtain ⟨g', hg', hin⟩ := id hq
    have hr : g' ∈ imageRegions proveImage tb := List.mem_append_left _ (List.mem_append_left _ hg')
    have hm := BarFix.mapped (hI.here.image g' hr).1 hin
    have hx : ∀ i < 1, q + BitVec.ofNat 64 i = q := fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact BitVec.add_zero q
    have ha : c.fr.Area q 1 := by
      refine ⟨fun i hi ↦ by rw [hx i hi]; exact hm, by unfold NoWrap; have := q.isLt; omega, ProverAsm.Runtime.apart_of_bytes (by omega) Nat.one_pos fun i hi ↦ ?_,
        fun i hi ↦ by rw [hx i hi]; exact (hI.fixed q hq).1⟩
      rw [hx i hi]
      exact fun hs ↦ hI.here.stk q hs ⟨g', hr, hin⟩
    have := area_same he (more := []) rfl rfl hA ha Nat.one_pos
    rwa [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero q] at this
  have R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem := realAt_of_walk he hI hrt hk hrt0 hs' hsV hHq hX fixed_same
  have hrt' : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data := hrt
  refine (plan_381_start_of hW hp' he he2 hvn hdk hset (hw _ _ _ hs') hcs hSt hSp htopo hpool hA R0 hHq hrt' hk (.of_map hR hM hcnt) hM (.of_map hRg hM) hro hvt hSd hbud hst hd hL hcl).mono fun s1 h1 ↦ h1.imp_right fun ⟨D, go⟩ ↦ ?_
  obtain ⟨r1, H1, d1, T, Fd, Nm, r2, H2, bs, ph, E, hNm, J⟩ := D.done
  have hwH : ∀ q, (eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks q → c.fr.Heapish q ∧ ¬ Hq q := fun q hq ↦ by
    have hin := slot_in hq
    have hb := mem_chBlk (g := g) (hs := hs) (bl := bl) (pos_of_in hin)
    refine ⟨?_, fun hx ↦ (mem_view.1 ((hrt'.live _).2 (.inl hb))).2 ⟨q, hx, hin⟩⟩
    obtain ⟨i, hi, rfl⟩ := range_exists hin
    exact hrt'.heapish hb i hi
  have hla := hrt0.2.1
  have hl0 := fdOf_live hsV
  obtain ⟨Hq', hback⟩ := moved_back_of (go (hp0 _ _ _ hs')) he hf hrt' hk hrt0 hsV hP.df hsub hstep (fun q hq ↦ (hwH q hq).2) E J
  obtain ⟨_, mv⟩ := moved_mv hla hsV E J
  -- what the dispatch may take was heap at the entry
  have src : ∀ {q}, Source r st.data (FdOf (readyVocab tb cell off σs ms) r st.data H) q → c.fr.Heapish q := fun {q} hq ↦ by
    rcases hq with hq | hq | ⟨b, hb, hin⟩
    · exact hrt.own q (.inl hq)
    · exact hk.heapish hq
    · obtain ⟨h1, q', h2, h3⟩ := hl0 b hb
      exact hrt.own q (.inr (.inl (.inr ⟨b, h1, ⟨q', hHq q' h2, h3⟩, hin⟩)))
  have old : ∀ q, ¬ c.fr.Heapish q → ¬ Source r st.data (FdOf (readyVocab tb cell off σs ms) r st.data H) q := fun q hq hx ↦ hq (src hx)
  have none0 : ∀ q, ¬ c.fr.Heapish q → (st.data.dmem.get? q).isSome := fun q hq ↦ by
    refine Classical.byContradiction fun hn ↦ old q hq (.inr (.inl ?_))
    simpa using hn
  -- a byte that was not heap, off the head's writes: as at 244
  have quiet : ∀ q, ¬ c.fr.Heapish q → d1.dmem.get? q = st.data.dmem.get? q → (OnStk c q → c.fr.base.toNat + 48 ≤ q.toNat) → s1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq e hs ↦ by
      have h1 := E.mv.stay (none0 q hq) (fun hx ↦ hq (hrt.own q (.inl hx))) fun _ hf ↦ hf.elim
      refine (J.same q h1.1 h1.2.1 (fun hx ↦ ?_) (fun hx ↦ hq (hwH q hx).1) hs).trans e
      rcases E.grow q hx with hx | hx
      · exact hq (hrt.own q (.inr (.inl (.inl (hHq q hx)))))
      · exact old q hq (hx.more fun _ hf ↦ hf.elim)
  obtain ⟨b1, b2, b3⟩ := base_nums he
  have hF : frameSize = 2896 := rfl
  have hfr : ∀ o, 48 ≤ o → o < frameSize + 8 → s1.data.dmem.get? (c.fr.base + BitVec.ofNat 64 o) = st.data.dmem.get? (c.fr.base + BitVec.ofNat 64 o) := fun o h1 h2 ↦ by
    have hs : OnStk c (c.fr.base + BitVec.ofNat 64 o) := he.ok.frame_scratch (ProverAsm.Runtime.inRange_add h2)
    refine quiet _ (fun hx ↦ he.ok.not_scratchRet_of_heapish hx hs) (E.frame o h1 h2) fun _ ↦ ?_
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hoff : ∀ q, ¬ c.fr.Heapish q → ¬ scratchRet c.m0 (c.S + frameSize) q → s1.data.dmem.get? q = st.data.dmem.get? q := fun q hq hs ↦ by
    refine quiet q hq ?_ fun hx ↦ absurd hx hs
    refine (E.mv.stay (none0 q hq) (fun hx ↦ hq (hrt.own q (.inl hx))) fun _ hf ↦ hf.elim).2.2.1 ?_
    rintro (hx | ⟨o, ho, hx⟩)
    · exact hs hx
    · obtain ⟨M, t, hv, hm⟩ := vocab_iff.1 R0.sh
      exact hq (hrt.own q (.inr (.inl (.inl (hHq q ((hm q).2 (.inl (obj_held hv R0.img.loader.scratch ho hx))))))))
  have hk1 : c.fr.Keeps s1.data := KeptOff.rel fun q h1 h2 ↦ by
    have hn : ¬ c.fr.Heapish q := fun hx ↦ hx.elim h1 (isNone_absurd h2)
    exact mv.kept q (old q hn) (none0 q hn)
  -- the ghosts and the blocks
  have eg : ∀ j, j ≠ 52 → j ≠ 156 → postG g j = g j := fun j h1 h2 ↦ postG_of g h1 h2
  have e48 := eg 48 (by decide) (by decide)
  have e34 := eg 34 (by decide) (by decide)
  have e32 := eg 32 (by decide) (by decide)
  have eev : evBlk hs.length (postG g) = evBlk hs.length g := by unfold evBlk; rw [e34]
  have etab : TabBlk nc (postG g) bl := by unfold TabBlk; rw [e32]; exact htab
  have hbl2 : ∀ {q}, InRegions (evBlk hs.length g ++ bl) q → s1.data.dmem.get? q = st.data.dmem.get? q := fun {q} ⟨b, hb, hin⟩ ↦ by
    have hbL : b ∈ eoBlks g hs bl := by
      show b ∈ chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl
      rw [List.append_assoc]
      exact List.mem_append_right _ hb
    obtain ⟨a1, a2, a3, a4, -⟩ := block_free he hHq hrt' hbL hin
    have hns : ¬ Source r st.data (fun _ ↦ False) q := fun hx ↦ hx.elim a2 fun hx ↦ hx.elim (isNone_absurd a1) fun ⟨_, hf, _⟩ ↦ hf
    have h1 := E.mv.stay a1 a2 fun _ hf ↦ hf.elim
    have hob : ¬ HeadWr c tb q := by
      rintro (hx | ⟨o, ho, hx⟩)
      · exact a4 hx
      · obtain ⟨M, t, hv, hm⟩ := vocab_iff.1 R0.sh
        exact a3 ((hm q).2 (.inl (obj_held hv R0.img.loader.scratch ho hx)))
    refine (J.same q h1.1 h1.2.1 (fun hx ↦ (E.grow q hx).elim a3 hns) (fun hx ↦ ?_) fun hx ↦ absurd hx a4).trans (h1.2.2.1 hob)
    have hin' := slot_in hx
    refine live_not_both hrt'.at'.2.1 ((hrt'.live _).2 (.inl (mem_chBlk (pos_of_in hin')))) ((hrt'.live _).2 (.inl hbL)) (fun e ↦ ?_) hin' hin
    subst e
    have hT0 := pos_of_in hin'
    rcases List.mem_append.1 hb with hb | hb
    · unfold evBlk at hb
      split at hb
      · exact absurd hb List.not_mem_nil
      · have e2 : 56 * eoTasks hs = 32 * hs.length := congrArg Prod.snd (List.mem_singleton.1 hb)
        unfold eoTasks at e2
        omega
    · rcases htab with ⟨-, rfl⟩ | ⟨h0, rfl⟩
      · exact absurd hb List.not_mem_nil
      · have e2 := List.mem_singleton.1 hb
        have h3 := hP.chTab hT0 h0
        obtain ⟨e3, e4⟩ := Prod.mk.inj e2
        unfold Apart at h3
        rw [e3] at h3
        have hT1 : 0 < (hs.length + 1023) / 1024 := Nat.pos_of_ne_zero hT0
        omega
  have hE : EoDone c nc hs ctrl N (postG g) (evBlk hs.length g ++ bl) s1.data.dmem :=
    { blocks := ⟨bl, by rw [eev], etab⟩
      ev := by
        rw [e34]
        refine hP.ev.of_agree fun j hj ↦ hbl2 ⟨(g 34, 32 * hs.length), ?_, inRange_add hj⟩
        rw [evBlk, ite_eq_right (by omega)]
        exact List.mem_append_left _ (List.mem_singleton_self _)
      at' := by
        rw [e32]
        refine hP.at'.of_agree fun j hj ↦ hbl2 ⟨(g 32, 4 * nc), ?_, inRange_add hj⟩
        rcases htab with ⟨h0, -⟩ | ⟨-, rfl⟩
        · omega
        · exact List.mem_append_right _ (List.mem_singleton_self _)
      mf := hP.mf
      none := hP.none
      g31 := (eg 31 (by decide) (by decide)).trans hP.g31
      g30 := (eg 30 (by decide) (by decide)).trans hP.g30
      g36 := (eg 36 (by decide) (by decide)).trans hP.g36
      g33 := (eg 33 (by decide) (by decide)).trans hP.g33
      g45 := (eg 45 (by decide) (by decide)).trans hP.g45
      cap := by rw [e34, eg 35 (by decide) (by decide)]; exact hP.cap
      evTab := fun h0 ↦ by unfold EvTab; rw [e34, e32]; exact hP.evTab h0
      chTab := by unfold ChTab; rw [e48, e32]; exact hP.chTab }
  have hslB : eoTasks hs ≠ 0 → (postG g 48, 56 * eoTasks hs) ∈ eoBlks g hs bl ++ bs := fun h0 ↦ by
    rw [e48]
    exact List.mem_append_left _ (mem_chBlk h0)
  have hsn : NoWrap (postG g 48) (56 * eoTasks hs) := by
    by_cases h0 : eoTasks hs = 0
    · rw [h0]
      unfold NoWrap
      have := (postG g 48).isLt
      omega
    · exact (hback.at'.2.1.2.2 _ ((hback.live _).2 (.inl (hslB h0)))).2.1
  have hbsM : ∀ t < eoTasks hs, ∀ b ∈ (ph t).blocks, b ∈ bs := fun t ht b hb ↦ J.perm.symm.subset (mem_prevBlocks.2 ⟨t, Nat.zero_le t, ht, hb⟩)
  have hheld : HeldM c (eoBlks g hs bl ++ bs) (EoMem R c nc hs ctrl N (postG g) (evBlk hs.length g ++ bl) ph) := by
    refine eoMem_held hR hRm (fun b hb ↦ ?_) hslB hsn fun t ht b hb ↦ ?_
    · show b ∈ chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl ++ bs
      rw [List.append_assoc (chBlk _ _)]
      exact List.mem_append_left _ (List.mem_append_right _ hb)
    · have h1 : b ∈ eoBlks g hs bl ++ bs := List.mem_append_right _ (hbsM t ht b hb)
      exact ⟨h1, (hback.at'.2.1.2.2 _ ((hback.live _).2 (.inl h1))).2.1⟩
  have hmem : EoMem R c nc hs ctrl N (postG g) (evBlk hs.length g ++ bl) ph s1.data.dmem := by
    refine ⟨hE, fun t ht ↦ ?_⟩
    rw [e48]
    obtain ⟨h1, h2⟩ := J.parts t ht
    exact ⟨h1, fun i hi ↦ (h2 i hi).imp fun p hp ↦ ⟨hp.1, fun j hj ↦ hNm _ (hp.2 j hj)⟩⟩
  have hperm : (eoBlks g hs bl ++ bs).Perm (slotsBlk (eoTasks hs) (postG g 48) ++ (RemBlk ph (eoTasks hs) 0 ++ (evBlk hs.length g ++ bl))) := by
    rw [e48]
    show (chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl ++ bs).Perm (chBlk (eoTasks hs) g ++ (prevBlocks ph 0 (eoTasks hs) ++ (evBlk hs.length g ++ bl)))
    rw [List.append_assoc (chBlk _ _), List.append_assoc (chBlk _ _)]
    exact List.Perm.append_left _ (List.perm_append_comm.trans (J.perm.append_right _))
  have hnd : (eoBlks g hs bl ++ bs).Nodup := by
    refine List.nodup_append.2 ⟨?_, J.nodup, fun a ha b hb e ↦ ?_⟩
    · have hT := hP.chTab
      have hV := hP.evTab
      unfold ChTab Apart at hT
      unfold EvTab Apart at hV
      show (chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl).Nodup
      have hsz : 56 * eoTasks hs = 32 * hs.length → hs.length = 0 := fun h ↦ by unfold eoTasks at h; omega
      have h0 : eoTasks hs = 0 ↔ hs.length = 0 := by unfold eoTasks; omega
      by_cases hn : hs.length = 0
      · have e1 : chBlk (eoTasks hs) g = [] := by unfold chBlk; rw [ite_eq_left (h0.2 hn)]
        have e2 : evBlk hs.length g = [] := by unfold evBlk; rw [ite_eq_left hn]
        rw [e1, e2]
        rcases htab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
      · have hne : hs ≠ [] := fun e ↦ hn (by rw [e]; rfl)
        have e1 : chBlk (eoTasks hs) g = [(g 48, 56 * eoTasks hs)] := by unfold chBlk; rw [ite_eq_right fun h ↦ hn (h0.1 h)]
        have e2 : evBlk hs.length g = [(g 34, 32 * hs.length)] := by unfold evBlk; rw [ite_eq_right hn]
        have n1 : (g 48, 56 * eoTasks hs) ≠ (g 34, 32 * hs.length) := fun e ↦ hn (hsz (Prod.mk.inj e).2)
        rw [e1, e2]
        rcases htab with ⟨-, rfl⟩ | ⟨hc, rfl⟩
        · simp [n1]
        · have n2 : (g 48, 56 * eoTasks hs) ≠ (g 32, 4 * nc) := fun e ↦ by
            obtain ⟨e3, e4⟩ := Prod.mk.inj e
            have := hT (fun h ↦ hn (h0.1 h)) hc
            rw [e3] at this
            omega
          have n3 : (g 34, 32 * hs.length) ≠ (g 32, 4 * nc) := fun e ↦ by
            obtain ⟨e3, e4⟩ := Prod.mk.inj e
            have := hV hne hc
            rw [e3] at this
            omega
          simp [n1, n2, n3]
    · subst e
      obtain ⟨h1, h2⟩ := mem_view.1 ((hrt'.live _).2 (.inl ha))
      have h3 := E.mv.live a h1 id
      rcases (J.new a hb).2.2 with hx | ⟨q, hq, hin⟩
      · exact hx h3
      · rcases E.grow q hq with hx | hx
        · exact h2 ⟨q, hHq q hx, hin⟩
        · exact source_not_live hla h1 (fun _ hf ↦ hf.elim) id hin hx
  refine ⟨eoBlks g hs bl ++ bs, evBlk hs.length g ++ bl, ph, ⟨hperm, hnd, eoDone_held, fun d hd ↦ ⟨hd.1, hd.2⟩, fun _ _ _ _ _ ↦ id⟩, ?_, T, E.lt, ?_⟩
  · refine
      { at' := post_at he hl hA D.pc (D.rsp.trans rfl) D.regs hk1 hfr hoff J.rt.2.2 ⟨D.df, fun _ _ ↦ rfl, ⟨_, hback⟩, hmem⟩
        hints := (eg 43 (by decide) (by decide)).trans hP.g43
        parts := (eg 49 (by decide) (by decide)).trans hP.g49
        buf := hslB
        held := hheld
        cap := fun d hd h0 ↦ ?_ }
    obtain ⟨⟨⟨h1, -⟩, h2, -⟩, -⟩ := hd.2 0 (Nat.pos_of_ne_zero h0)
    rw [show postG g 48 + BitVec.ofNat 64 (56 * 0) = postG g 48 from BitVec.add_zero _] at h1
    exact ⟨_, h1, by omega⟩
  · exact topoIs_at J.topo E.topo

/-- **`dispatch_381` for the stops of a call in the memory `w`** (`StartStopsAt`; `hw`: in each state of the dispatch, a `TOPOLOGY` that is not set was not set in `w`). -/
theorem dispatch_381_at (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hl : EoLabRo c) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    {Stp Cs : MachineState → Prop} {w : DataMem} (hset : StartStopsAt ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms w) (hw : ∀ r Hq d, Sh'.At r d Hq → TopoCold d → TopoCold w) (hcs : ∀ st, Cs st → Stp st) (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off) (hf : c.fr.rt = plainRt rt Sh') (hI : EoImage c tb off σe)
    (hR : ReadsOff c R) (hRm : ∀ q, R q → (c.m0.dmem.get? q).isSome) (hRg : ∀ q, R q → GotApart q 1) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N)
    (hcnt : (hs.flatMap (·.2)).length < 2 ^ 32) (hro : EoPlanRo c) (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk Cs)
    (hd : DrainSpecMachine rt Sd cell off) (hL : LoneLib rt tb) (hcl : ∀ tb', ClosFn rt Sd tb' Cs)
    (hlink : ∀ r Hq L d, c.fr.RtNow (plainView r Hq) L d → c.fr.Keeps d → Sh'.At r d.dmem Hq →
      HeldLink Sh' (readyVocab tb cell off σs ms) rt (InRegions (proveImage.writable ++ proveImage.cells tb)) r d Hq)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ bl E ph, PlanParts R c nc hs (EoMem R c nc hs ctrl N (postG g) E ph) (fun _ ↦ False) bl (postG g) E
      (EoDone c nc hs ctrl N (postG g) E) ph ∧ PlanDone k c nc hs (EoMem R c nc hs ctrl N (postG g) E ph) (fun _ ↦ False) bl (postG g) st' ∧
        ∃ T < 2 ^ 64, TopologyAt T st'.data.dmem) st :=
  dispatch_381_of (W := fun _ ↦ True) hp' he he2 hl hvn hdk (fun hu ↦ ⟨fun hS hs hc ↦ ((hset.pool hu).run hS hs hc).of_true⟩) (fun _ _ _ _ _ _ _ ↦ trivial) hset hw hcs hSt hSp htopo hpool hf hI hR hRm hRg hM hcnt hro hvt hSd hbud hst hd hL hcl
    (fun r Hq L d h1 h2 h3 ↦ (hlink r Hq L d h1 h2 h3).of) hA

/-- **`Plan::new`'s dispatch in the walk**: a stop, or 381 with the parts, and `TOPOLOGY` detected. `hlink`: the walk's shared memory at 244 holds the ready state and takes its steps. -/
theorem dispatch_381 (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hl : EoLabRo c) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    {Stp Cs : MachineState → Prop} (hset : StartStops ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms) (hcs : ∀ st, Cs st → Stp st) (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off) (hf : c.fr.rt = plainRt rt Sh') (hI : EoImage c tb off σe)
    (hR : ReadsOff c R) (hRm : ∀ q, R q → (c.m0.dmem.get? q).isSome) (hRg : ∀ q, R q → GotApart q 1) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N)
    (hcnt : (hs.flatMap (·.2)).length < 2 ^ 32) (hro : EoPlanRo c) (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk Cs)
    (hd : DrainSpecMachine rt Sd cell off) (hL : LoneLib rt tb) (hcl : ∀ tb', ClosFn rt Sd tb' Cs)
    (hlink : ∀ r Hq L d, c.fr.RtNow (plainView r Hq) L d → c.fr.Keeps d → Sh'.At r d.dmem Hq →
      HeldLink Sh' (readyVocab tb cell off σs ms) rt (InRegions (proveImage.writable ++ proveImage.cells tb)) r d Hq)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ bl E ph, PlanParts R c nc hs (EoMem R c nc hs ctrl N (postG g) E ph) (fun _ ↦ False) bl (postG g) E
      (EoDone c nc hs ctrl N (postG g) E) ph ∧ PlanDone k c nc hs (EoMem R c nc hs ctrl N (postG g) E ph) (fun _ ↦ False) bl (postG g) st' ∧
        ∃ T < 2 ^ 64, TopologyAt T st'.data.dmem) st := by
  obtain ⟨w, hs, hw⟩ := hset.exists_at
  exact dispatch_381_at hp' he he2 hl hvn hdk hs (fun _ _ d _ ↦ hw d) hcs hSt hSp htopo hpool hf hI hR hRm hRg hM hcnt hro hvt hSd hbud hst hd hL hcl hlink hA

/-- **The parts' loop's interface.** -/
theorem planDispatchP (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hl : EoLabRo c) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    {Stp Cs : MachineState → Prop} (hset : StartStops ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms) (hcs : ∀ st, Cs st → Stp st) (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off) (hf : c.fr.rt = plainRt rt Sh') (hI : EoImage c tb off σe)
    (hR : ReadsOff c R) (hRm : ∀ q, R q → (c.m0.dmem.get? q).isSome) (hRg : ∀ q, R q → GotApart q 1) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N)
    (hcnt : (hs.flatMap (·.2)).length < 2 ^ 32) (hro : EoPlanRo c) (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk Cs)
    (hd : DrainSpecMachine rt Sd cell off) (hL : LoneLib rt tb) (hcl : ∀ tb', ClosFn rt Sd tb' Cs)
    (hlink : ∀ r Hq L d, c.fr.RtNow (plainView r Hq) L d → c.fr.Keeps d → Sh'.At r d.dmem Hq →
      HeldLink Sh' (readyVocab tb cell off σs ms) rt (InRegions (proveImage.writable ++ proveImage.cells tb)) r d Hq) :
    PlanDispatchP Stp R k c nc hs ctrl N tb (EoDone c nc hs ctrl N) := fun _ _ hA ↦
  (dispatch_381 hp' he he2 hl hvn hdk hset hcs hSt hSp htopo hpool hf hI hR hRm hRg hM hcnt hro hvt hSd hbud hst hd hL hcl hlink hA).mono fun _ h ↦ h.imp_right fun ⟨bl, E, ph, h1, h2, _⟩ ↦
    ⟨_, _, bl, _, E, ph, h1, h2⟩

end

#guard_axioms dispatch_381_of
#guard_axioms dispatch_381
#guard_axioms planDispatchP

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
