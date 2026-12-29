module

public import ProverX64V3Clmul.Execute.SegRun.Top.LinksMove
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinOut
public import ProverAsm.Model.Segments.FixupsOk
import ProverAsm.Heavy

/-!
# The cut `Ran` (2131) after the segments' dispatch (x86-64)

- `launch_ran`: from the launch (`LIn`, `LHdrs`, `PoolSite`, RBX) and the end of the dispatch (`SegOut` with `CellOut`), the merge's first cut `Merge.AtRan`, the outputs at `ob`, which the frame's word `536` has.
- `ran_slots`: each output holds the model's segment.

Premises that are not facts of the launch: `hro`, the read-only data is quiet w.r.t. the pool; `hgr`, the links' static empty group too; `hw`: the pool's
environment (`Ctx.E`) writes the bytes that a dispatch may change (`SiteW`), or they were free at the entry (`EnvW`); `hEr`: what it reads no dispatch changes. `hfit` is
for `SiteIn` only.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt TableStep tableNew tableLabel tableBytes tableCellZ inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (outBytes runBytes WorkerW SegRan SegRanFix OutLen outsBlocks heapAt_fixups slot)
open ProverX64V3Clmul.Execute.SegRun.Worker (SegJob)
open ProverX64V3Clmul.Pool.SegRun (CellOut SegOut)
open ProverX64V3Clmul.Pool.FinishCall (SiteG RtReach live_eq live_mapped linePos inRange_first)

@[expose] public section

end

public section

/-- **A segment's result has its fixups in memory**: the walk's fixups are well formed (`segWalk_fixOk`), and the worker's kit has them (`heapAt_fixups`). -/
theorem ran_fixups [Kraken.Labels] {reads : BitVec 64 → Prop}
    {en : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop} {plan : ProverAsm.Model.Execute.Plan} {s : WalkState GPow} {p : Prediction Arg}
    {bs : List Nat} {i : Nat} {base : BitVec 64} {pg : Nat → BitVec 64} {bl : List Region} {d : DataMem}
    (h : SegRan (SegWalk.Kit.workerKit reads en) plan s p bs i base pg bl d) (hlow : ∀ b ∈ bl, b.1.toNat + b.2 < 2 ^ 64) : SegRanFix plan s p bs i base bl d := by
  obtain ⟨r, hw, -, -, hH, -⟩ := h
  refine ⟨r, hw, fun g hg ↦ heapAt_fixups (hH g hg).1 hlow ?_⟩
  rcases ho : ProverAsm.Model.Segments.segOut (ProverAsm.Model.Segments.segMachine plan) r with _ | ⟨s', g'⟩
  · rw [ho] at hg; cases hg
  · rw [ho] at hg
    cases hg
    obtain ⟨rfl, -⟩ := ProverAsm.Model.Segments.segOut_some ho
    exact ProverAsm.Model.Segments.segWalk_fixOk hw

/-! ## The claims' stretches -/

/-- Each task is in a claim of the tiling. -/
theorem tiles_cover {T n : Nat} : ∀ {cs : List Claim} {c : Nat}, Tiles T c n cs → ∀ j, c ≤ j → j < n → ∃ k ∈ cs, k.start ≤ j ∧ j < k.stop
  | [], c, h, j, h1, h2 => by
    have h : n ≤ c := h
    omega
  | k :: ks, c, ⟨h0, _, _, _, h⟩, j, h1, h2 => by
    by_cases e : j < k.stop
    · exact ⟨k, List.mem_cons_self, by omega, e⟩
    · obtain ⟨k', h3, h4⟩ := tiles_cover h j (by omega) h2
      exact ⟨k', List.mem_cons_of_mem _ h3, h4⟩

/-- … and in one only. -/
theorem tiles_one {T n : Nat} : ∀ {cs : List Claim} {c : Nat}, Tiles T c n cs → ∀ k ∈ cs, ∀ k' ∈ cs, ∀ j, k.start ≤ j → j < k.stop → k'.start ≤ j → j < k'.stop → k = k'
  | k0 :: ks, c, ⟨h0, _, _, _, h⟩, k, hk, k', hk', j, h1, h2, h3, h4 => by
    rcases List.mem_cons.mp hk with e1 | m1 <;> rcases List.mem_cons.mp hk' with e2 | m2
    · exact e1.trans e2.symm
    · subst e1
      have := h.start_le k' m2
      omega
    · subst e2
      have := h.start_le k m1
      omega
    · exact tiles_one h k m1 k' m2 j h1 h2 h3 h4

/-- Two places of a list without repetitions do not give one block. -/
theorem nodup_flatMap_one {α β : Type} {f : α → List β} : ∀ {l : List α}, (l.flatMap f).Nodup → ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ b ∈ f i, b ∉ f j
  | x :: l, h, i, hi, j, hj, hne, b, hb, hb' => by
    rw [List.flatMap_cons] at h
    obtain ⟨-, h2, h3⟩ := List.nodup_append'.mp h
    rcases List.mem_cons.mp hi with e1 | m1 <;> rcases List.mem_cons.mp hj with e2 | m2
    · exact hne (e1.trans e2.symm)
    · subst e1
      exact h3 hb (List.mem_flatMap.mpr ⟨j, m2, hb'⟩)
    · subst e2
      exact h3 hb' (List.mem_flatMap.mpr ⟨i, m1, hb⟩)
    · exact nodup_flatMap_one h2 i m1 j m2 hne b hb hb'

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n S : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {hc hd ha hpv hs hcv : VecHdr}
  {ent : Nat → BitVec 64 × Nat} {pcs : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat}

/-- **Each output's blocks**, from the claims' results: `obl j` are the blocks of output `j`, all of them the claims', and each once. -/
theorem Joined.outs {j : SegJob GPow} {σ' : RtState} {l' : Nat → BitVec 64 × Nat} {tb' : Option GPowHdr} {cs : List Claim} {gs : Claim → List Region} {d d' : DataMem}
    (J : Joined c P j σ l tb d σ' l' tb' cs gs d') : ∃ obl : Nat → List Region,
      (∀ i < j.segs, SegRun.SegRanL j.K j.plan j.s j.p j.bs i j.E.base j.pg (obl i) j.pcs d') ∧ (∀ i < j.segs, ∀ b ∈ obl i, ∃ cl ∈ cs, b ∈ gs cl) ∧
      (∀ cl ∈ cs, ∀ b ∈ gs cl, ∃ i < j.segs, b ∈ obl i) ∧ (outsBlocks obl j.segs).Nodup := by
  have h1 : ∀ i, ∃ cl, i < j.segs → cl ∈ cs ∧ cl.start ≤ i ∧ i < cl.stop := fun i ↦ by
    by_cases h : i < j.segs
    · obtain ⟨cl, h1, h2⟩ := tiles_cover J.tiles i (Nat.zero_le _) h
      exact ⟨cl, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨⟨0, 0, 0⟩, fun h' ↦ absurd h' h⟩
  have h2 : ∀ cl, ∃ bs : Nat → List Region, cl ∈ cs → (gs cl).Perm ((List.range' cl.start (cl.stop - cl.start)).flatMap bs) ∧
      ((List.range' cl.start (cl.stop - cl.start)).flatMap bs).Nodup ∧
        ∀ i, cl.start ≤ i → i < cl.stop → SegRun.SegRanL j.K j.plan j.s j.p j.bs i j.E.base j.pg (bs i) j.pcs d' := fun cl ↦ by
    by_cases h : cl ∈ cs
    · obtain ⟨bs, h⟩ := J.ran cl h
      exact ⟨bs, fun _ ↦ h⟩
    · exact ⟨fun _ ↦ [], fun h' ↦ absurd h' h⟩
  obtain ⟨K, hK⟩ := Classical.axiomOfChoice h1
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice h2
  have mem : ∀ {i : Nat} {cl : Claim}, cl.start ≤ i → i < cl.stop → i ∈ List.range' cl.start (cl.stop - cl.start) := fun h1 h2 ↦ List.mem_range'_1.mpr ⟨h1, by omega⟩
  have one : ∀ i < j.segs, ∀ cl ∈ cs, cl.start ≤ i → i < cl.stop → K i = cl := fun i hi cl hcl a b ↦
    tiles_one J.tiles _ (hK i hi).1 cl hcl i (hK i hi).2.1 (hK i hi).2.2 a b
  have sub : ∀ i < j.segs, ∀ b ∈ B (K i) i, b ∈ gs (K i) := fun i hi b hb ↦
    (hB _ (hK i hi).1).1.mem_iff.mpr (List.mem_flatMap.mpr ⟨i, mem (hK i hi).2.1 (hK i hi).2.2, hb⟩)
  refine ⟨fun i ↦ B (K i) i, fun i hi ↦ (hB _ (hK i hi).1).2.2 i (hK i hi).2.1 (hK i hi).2.2, fun i hi b hb ↦ ⟨K i, (hK i hi).1, sub i hi b hb⟩, fun cl hcl b hb ↦ ?_, ?_⟩
  · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.mp ((hB cl hcl).1.mem_iff.mp hb)
    rw [List.mem_range'_1] at hi
    have hle := (J.tiles.claimOf cl hcl).2.1
    have hi' : i < j.segs := by omega
    exact ⟨i, hi', by show b ∈ B (K i) i; rw [one i hi' cl hcl hi.1 (by omega)]; exact hb⟩
  · refine List.nodup_flatMap.mpr ⟨fun i hi ↦ ?_, List.pairwise_lt_range.imp_of_mem fun {i i'} hi hi' hlt b hb hb' ↦ ?_⟩
    · have hi := List.mem_range.mp hi
      exact (List.nodup_flatMap.mp (hB _ (hK i hi).1).2.1).1 i (mem (hK i hi).2.1 (hK i hi).2.2)
    · have hi := List.mem_range.mp hi
      have hi' := List.mem_range.mp hi'
      by_cases e : K i = K i'
      · have hb' : b ∈ B (K i') i' := hb'
        rw [← e] at hb'
        exact nodup_flatMap_one (hB _ (hK i hi).1).2.1 i (mem (hK i hi).2.1 (hK i hi).2.2) i' (mem (e ▸ (hK i' hi').2.1) (e ▸ (hK i' hi').2.2)) (by omega) b hb hb'
      · exact J.apart _ (hK i hi).1 _ (hK i' hi').1 e b (sub i hi b hb) (sub i' hi' b hb')

/-! ## The bytes that the dispatch changed -/

omit [Host] in
/-- A byte of the call's stack that is none of its scratch is one of the return address's, which `run`'s frame has at `R + 2440`. -/
theorem ret_frame [Kraken.Labels] {c : Ctx} {q : BitVec 64} (h : scratchRet c.m0 (c.S + segRunFrame) q) (hn : ¬ scratch c.m0 (c.S + segRunFrame) q) :
    ∃ o, 2440 ≤ o ∧ o < 2448 ∧ q = c.R + BitVec.ofNat 64 o := by
  unfold scratchRet at h
  unfold scratch at hn
  generalize c.S + segRunFrame = N at h hn
  obtain ⟨hi, e⟩ := eq_add_of_inRange h
  generalize (q - (rspOf c.m0 - BitVec.ofNat 64 N)).toNat = i at hi e
  subst e
  have h1 : N ≤ i := Classical.byContradiction fun h ↦ hn (inRange_off0 (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  refine ⟨2440 + k, by omega, by omega, ?_⟩
  show _ = rspOf c.m0 - BitVec.ofNat 64 2440 + _
  rw [BitVec.ofNat_add N, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.ofNat_add 2440, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **The dispatch's effect for the merge** (`LaunchEff`), with the claims' blocks `nb` by name. -/
theorem launch_eff (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem) {b : BitVec 64} {m' : MachineData} {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    (ho : SegOut (site c P σ l st.data.dmem) c.rt (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb) End b m')
    {σ' : RtState} {l' : Nat → BitVec 64 × Nat} {tb' : Option GPowHdr} {cs : List Claim} {gs : Claim → List Region}
    (J : Joined c P (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) σ l tb st.data.dmem σ' l' tb' cs gs m'.dmem) :
    LaunchEff c yp p n ob pg bl own (σ'.live.filter fun b ↦ decide (b ∉ σ.live ∧ b ∉ tableNew tb tb')) (SiteW (site c P σ l st.data.dmem)) σ tb st.data.dmem σ' tb' m'.dmem := by
  have hla := J.rt.2.1
  have S0 : AtSite c P σ' l' none [] m'.dmem := J.site (fun _ h ↦ absurd h List.not_mem_nil) fun q hq ↦ by
    rcases hq with hq | ⟨_, h, -⟩
    · have h0 := A.table q (.inl hq)
      exact ⟨h0.1.move J.reach, h0.2⟩
    · cases h
  -- a scratch's line is live at both ends
  have line : ∀ i < c.threads, ∀ q, InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q → lineBlock (l i) ∈ σ.live ∧ lineBlock (l i) ∈ σ'.live := fun i hi q hq ↦ by
    have h1 : 0 < (l i).2 → lineBlock (l i) ∈ σ.live := (A.ctx.tls i hi).2.1
    exact ⟨h1 (linePos hq), J.live _ (h1 (linePos hq))⟩
  have src : ∀ q, RtMem σ c.threads l st.data.dmem q → (∀ i < c.threads, ¬ InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q) → σ.own q ∨ (st.data.dmem.get? q).isNone :=
    fun q h hn ↦ h.imp_right fun h ↦ h.resolve_right fun ⟨i, hi, hq⟩ ↦ hn i hi hq
  exact {
    kept := fun q ho hm ↦ by
      by_cases h : RtMem σ c.threads l st.data.dmem q
      · rcases h with h | h | ⟨i, hi, hq⟩
        · exact absurd h ho
        · exact (isSome_isNone hm h).elim
        · exact live_mapped hla (line i hi q hq).2 hq
      · exact J.reach.kept q h hm
    same := fun q hq ↦ by
      have hq : ¬ (σ.own q ∨ scratch c.m0 (c.S + segRunFrame) q ∨ WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q ∨
        TableMem tb' q ∨ SiteW (site c P σ l st.data.dmem) q ∨ (st.data.dmem.get? q).isNone) := hq
      simp only [not_or] at hq
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
      by_cases hg : ∃ s ∈ runtimeSyms, ∃ i < 8, q = gotAddr s + BitVec.ofNat 64 i
      · obtain ⟨s, hs, i, hi, rfl⟩ := hg
        rw [(J.rt.2.2.1 s hs).1.get? hi, (L.sofar.got.1 s hs).1.get? hi]
      by_cases hs : scratchRet c.m0 (c.S + segRunFrame) q
      · obtain ⟨o, h7, h8, rfl⟩ := ret_frame hs h2
        exact ho.fr o h8 (.inr (by omega))
      refine ho.still q ⟨Option.isSome_iff_ne_none.mpr fun e ↦ h6 (by rw [show st.data.dmem.get? q = none from e]; rfl), ⟨h1, fun s hs' i hi hx ↦ hg ⟨s, hs', i, hi, (BarFix.one hx).symm⟩, fun i hi hx ↦ h5 (.inr (.inr ⟨i, hi, hx⟩))⟩,
        fun hx ↦ hs ((stk_iff c st.data.dmem q).1 hx), fun hx ↦ h5 (.inl hx), fun hT ↦ ⟨fun hx ↦ h5 (.inr (.inl ⟨hT, .inl hx⟩)), fun hx ↦ h5 (.inr (.inl ⟨hT, .inr hx⟩))⟩⟩ ?_
      rintro (hx | hx)
      · exact h3 hx
      · exact h4 (.inl hx)
    frame := fun o h1 h2 ↦ ho.fr o h1 h2
    own := fun q hq ↦ src q (J.reach.own q hq) fun i hi hin ↦ by
      obtain ⟨h1, e⟩ := eq_add_of_inRange hin
      exact hla.1 _ (line i hi q hin).2 _ h1 (by rw [e]; exact hq)
    live := J.live
    fresh := fun x hx hn ↦ ⟨(hla.2.2 x hx).2.2.2.2.1, fun q hq ↦ src q (J.reach.newLive x hx hn q hq) fun i hi hin ↦
      hn (live_eq hla hx (line i hi q hin).2 hq hin ▸ (line i hi q hin).1)⟩
    apart := hla
    nb := ⟨fun b hb ↦ ⟨(List.mem_filter.mp hb).1, (of_decide_eq_true (List.mem_filter.mp hb).2).1⟩, List.Pairwise.filter _ hla.2.1⟩
    step := J.step
    table := J.table
    tableNew := fun b hb ↦ (J.new b (.inr hb)).2.1 }

/-- **The cut `Ran` after the segments' dispatch** (see the module's docstring). -/
theorem launch_ran (hsl : ProverAsm.Runtime.SmallLive c.rt) (hN : SegWalk.NoLong c.K.reads) (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hR : RoomIn yp p)
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem) (hwit : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (site c P σ l st.data.dmem).it.toNat)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → (site c P σ l st.data.dmem).Still q)
    (hw : ∀ q, SiteW (site c P σ l st.data.dmem) q → EnvW c q) (hfit : ReadsOff c → ScratchDtpoff P.off) (hEr : ∀ q, c.E.reads (c.virt st.data.dmem) q → (site c P σ l st.data.dmem).Still q)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)) (hcnt : CountsBy s) {st' : MachineState} (ho : SegEnd c P σ l tb (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem (reg st.data .rbx) st') :
    ∃ nb σ' tb', Merge.AtRan c s t yp p n es' bl (own ++ nb) σ' tb' st' ∧ SiteIn c σ' tb' (bl ++ (own ++ nb)) st'.data.dmem ∧
      (ExecOnce.LinksStatic st.data.dmem c.ma → ExecOnce.LinksStatic st'.data.dmem c.ma) ∧ (∃ pg obl, RanSegs c yp p n ob pg obl (own ++ nb) st'.data.dmem) ∧
      WordAt st'.data.dmem (c.R + 536#64) 8 ob.toNat := by
  obtain ⟨hpc, ho⟩ := ho
  obtain ⟨σ', l', tb', cs, gs, J⟩ := launch_out hsl hN L hH hR A hwit hro ho
  have E := launch_eff L A ho J
  obtain ⟨obl, o1, o2, o3, o4⟩ := J.outs
  change ∀ i < segmentCount n c.threads, _ at o1
  change ∀ i < segmentCount n c.threads, _ at o2
  change ∀ cl ∈ cs, ∀ b ∈ gs cl, ∃ i < segmentCount n c.threads, b ∈ obl i at o3
  change (outsBlocks obl (segmentCount n c.threads)).Nodup at o4
  generalize enb : (σ'.live.filter fun b ↦ decide (b ∉ σ.live ∧ b ∉ tableNew tb tb')) = nb at E
  have hnb : ∀ b, b ∈ nb ↔ b ∈ σ'.live ∧ b ∉ σ.live ∧ b ∉ tableNew tb tb' := fun b ↦ by rw [← enb, List.mem_filter, decide_eq_true_iff]
  have hla := J.rt.2.1
  have hso := L.sofar
  have hT0 : DlogTableAt c.σ0 c.m0.dmem c.tb0 := L.orig.table
  have hobl : ∀ i < segmentCount n c.threads, ∀ b ∈ obl i, b ∈ nb := fun i hi b hb ↦ by
    obtain ⟨cl, hcl, h⟩ := o2 i hi b hb
    exact (hnb b).mpr ⟨(J.new b (.inl ⟨cl, hcl, h⟩)).1, (J.new b (.inl ⟨cl, hcl, h⟩)).2.1, J.off cl hcl b h⟩
  have hnbO : ∀ b ∈ nb, ∃ i < segmentCount n c.threads, b ∈ obl i := fun b hb ↦ by
    obtain ⟨h1, h2, h3⟩ := (hnb b).mp hb
    obtain ⟨cl, hcl, h⟩ := (J.only b h1 h2).resolve_right h3
    exact o3 cl hcl b h
  have hOd : ProverAsm.Statement.TranscriptTier.Disjoint (outsBlocks obl (segmentCount n c.threads)) := by
    have hm : ∀ b ∈ outsBlocks obl (segmentCount n c.threads), b ∈ σ'.live := fun b hb ↦ by
      obtain ⟨i, hi, hb⟩ := List.mem_flatMap.mp hb
      exact ((hnb b).mp (hobl i (List.mem_range.mp hi) b hb)).1
    exact ⟨fun b hb ↦ (hla.2.2 b (hm b hb)).2.1, List.Pairwise.imp_of_mem (fun h1 h2 hne ↦ apart_of_ne hla.2.1 (hm _ h1) (hm _ h2) hne) o4⟩
  -- the pool's bytes are none of the merge's
  have hPo : PoolOff c (bl ++ own) st.data.dmem (SiteW (site c P σ l st.data.dmem)) := fun q hq ↦
    ⟨fun h ↦ quiet_siteW (hro q (constRead_ro h)).1 hq, fun ⟨x, hx, hin⟩ ↦ (List.mem_append.mp hx).elim (fun hx ↦ quiet_siteW (A.objs q ⟨x, hx, hin⟩).1 hq)
      (fun hx ↦ quiet_siteW (A.blk_quiet hso hx hin).1 hq), fun ctrl h1 h2 h3 ↦ quiet_siteW (hgr ctrl h1 h2 q h3) hq⟩
  -- the call's state after the dispatch
  let M : MachineData := { st'.data with dmem := st.data.dmem }
  have h0 : ∀ {q}, scratch M 0 q → False := fun h ↦ Nat.not_lt_zero _ h
  have hS : Sofar c σ' (bl ++ own ++ nb) tb' st'.data.dmem := by
    refine hso.callT (S' := 0) (m := M) (m' := st'.data) (Wp := SiteW (site c P σ l st.data.dmem))
      (G := fun q ↦ (scratch c.m0 (c.S + segRunFrame) q ∨ WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q) ∨
        TableMem tb' q ∨ SiteW (site c P σ l st.data.dmem) q) rfl (fun _ h ↦ (h0 h).elim) (fun q hq ↦ ?_) hw (fun q hq h ↦ quiet_siteW (hEr q h) hq)
      (fun q hq ↦ quiet_siteW (hro q hq).1) hT0 J.step J.table (fun q hq ↦ hso.tabReads q hq)
      ⟨⟨fun _ _ ↦ rfl, fun q hq hm ↦ E.kept q (fun h ↦ hq (.inl h)) hm⟩, J.rt.1, hla, fun q hq ↦ E.same q fun h ↦ hq ?_, fun q hq ↦ (E.own q hq).imp_right .inl, J.rt.2.2, J.reach.threads⟩
      E.own (fun q hq _ ↦ J.hole q hq) (fun b hb hn ↦ ?_) (fun b hb ↦ ((hnb b).mp hb).2) E.tableNew (fun x hx ↦ ?_)
    · rcases hq with (hq | hq) | hq | hq
      · exact .inl (.inl hq)
      · obtain ⟨x, hx, hin⟩ := L.keep.workerW_in hq
        exact .inl (.inr ⟨x, List.mem_append_right _ hx, hin⟩)
      · exact .inr (.inl hq)
      · exact .inr (.inr hq)
    · rcases h with h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl (.inl (.inl h))))
      · exact .inr (.inr (.inl (.inl (.inr h))))
      · exact .inr (.inr (.inl (.inr (.inl h))))
      · exact .inr (.inr (.inl (.inr (.inr h))))
      · exact .inr (.inr (.inr h))
    · obtain ⟨h1, h2, -, -, -, -⟩ := hla.2.2 b hb
      refine ⟨h1, h2, fun i hi ↦ ?_⟩
      have h3 := (E.fresh b hb hn).2 _ (inRange_off0 hi)
      refine ⟨h3.imp_right .inl, hla.1 b hb i hi, fun hs ↦ ?_⟩
      have hs : InRange (rspOf st'.data - BitVec.ofNat 64 0) (0 + 8) (b.1 + BitVec.ofNat 64 i) := hs
      rw [show rspOf st'.data = c.R from ho.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at hs
      obtain ⟨o, h4, e⟩ := range_exists hs
      rw [e] at h3
      have h5 := hso.stack_good (fr_stack hso (i := o) (by omega))
      exact h3.elim h5.1 (isSome_isNone h5.2)
    · rcases hx with hx | hx | hx
      · exact ((hnb x).mp hx).1
      · exact J.live x hx
      · exact (J.new x (.inr hx)).1
  -- the segments' results
  have fw : ∀ {o v : Nat}, o + 8 ≤ 2448 → (o + 8 ≤ 16 ∨ 24 ≤ o) → WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v → WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) 8 v :=
    fun h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact E.frame _ (by omega) (by omega)
  have hlow : ∀ i < segmentCount n c.threads, ∀ b ∈ obl i, b.1.toNat + b.2 < 2 ^ 64 := fun i hi b hb ↦ (hla.2.2 b ((hnb b).mp (hobl i hi b hb)).1).2.2.2.2.2
  have hran : ∀ i < segmentCount n c.threads, SegRan c.KS c.plan yp p (Pass.bs n c.threads) i ob pg (obl i) st'.data.dmem := fun i hi ↦ (o1 i hi).1.of_heap rfl
  have hsegs : RanSegs c yp p n ob pg obl (own ++ nb) st'.data.dmem :=
    ⟨List.mem_append_left _ L.keep.keep.out, fun i hi b hb ↦ List.mem_append_right _ (hobl i hi b hb), (hla.2.2 _ (J.live _ (hso.live_of_lv (List.mem_append_right bl L.keep.keep.out)))).2.2.2.2.2,
      hlow, fun i hi ↦ ⟨hran i hi, ran_fixups (hran i hi) (hlow i hi)⟩⟩
  have Ag := L.keep.agree L.layout hso E hPo
  have hcv := (launchJob_ok (S := S) hsl (launchNames_of hN L hH) L hH hR).counts
  have hcounts : RanCounts c ob (segmentCount n c.threads) st'.data.dmem := by
    refine ⟨pcs, ?_, fun i hi hne ↦ (o1 i hi).2 hne⟩
    have h1 : WordAt st.data.dmem (c.ra + 24#64 + 16#64) 8 pcs := hcv
    rw [show c.ra + 24#64 + 16#64 = c.ra + 40#64 by rw [BitVec.add_assoc]; rfl] at h1
    exact h1.of_agree fun i hi ↦ Ag.objs (c.ra, runBytes) (by simp [objRegions]) _ (ProverX64V3Clmul.Hints.inRange_off (by show 40 + i < runBytes; unfold runBytes; omega))
  have hrk := L.keep.ran L.layout hso E hPo hS hobl hnbO hOd
  -- the pool's site
  have S0 : AtSite c P σ' l' none [] st'.data.dmem := J.site (fun _ h ↦ absurd h List.not_mem_nil) fun q hq ↦ by
    rcases hq with hq | ⟨_, h, -⟩
    · have h0 := A.table q (.inl hq)
      exact ⟨h0.1.move J.reach, h0.2⟩
    · cases h
  have hsite : AtSite c P σ' l' tb' (bl ++ (own ++ nb)) st'.data.dmem := by
    refine J.site (fun b hb ↦ ?_) fun q hq ↦ ?_
    · rw [← List.append_assoc] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact A.needs_reach J.reach (fun i hi e ↦ A.blks b hb (.inl ⟨i, hi, by rw [e, J.lines i hi]⟩)) fun _ ↦ A.blks b hb
      · obtain ⟨i, hi, h⟩ := hnbO b hb
        obtain ⟨cl, hcl, h⟩ := o2 i hi b h
        exact (J.new b (.inl ⟨cl, hcl, h⟩)).2.2
    · have old : TableMem tb q → Quiet (site c P σ' l' st'.data.dmem) q := fun h ↦ ⟨(A.table q h).1.move J.reach, (A.table q h).2⟩
      rcases hq with hq | ⟨g, e, x, hx, hin⟩
      · exact old (.inl hq)
      by_cases hb : tb.isSome
      · exact old (.inr ⟨g, (J.step hb).symm.trans e, x, hx, hin⟩)
      · have hn : x ∈ tableNew tb tb' := by
          rw [Option.not_isSome_iff_eq_none.mp hb, e]
          exact hx
        exact quiet_live S0.ctx S0.ready S0.image hS (J.new x (.inr hn)).1 (J.new x (.inr hn)).2.2 hin
  have b := L.launch.base
  have hsaved : Saved c st'.data.dmem := by
    obtain ⟨h1, h2⟩ := b.saved
    exact ⟨fun i hi ↦ fw (by simp [savedRegs] at hi; omega) (by omega) (h1 i hi), fw (o := 2440) (by decide) (by decide) h2⟩
  have hslots : ∃ it, HeadSlots c it st'.data.dmem := by
    obtain ⟨it, h⟩ := L.launch.slots
    exact ⟨it, fw (o := 8) (by decide) (by decide) h.ma, fw (o := 120) (by decide) (by decide) h.ra,
      fw (o := 272) (by decide) (by decide) h.la, fw (o := 320) (by decide) (by decide) h.res,
      fw (o := 440) (by decide) (by decide) h.pl, fw (o := 1016) (by decide) (by decide) h.plan8,
      fw (o := 760) (by decide) (by decide) h.plan16, fw (o := 752) (by decide) (by decide) h.plan40,
      fw (o := 1008) (by decide) (by decide) h.plan32, fw (o := 976) (by decide) (by decide) h.links,
      fw (o := 656) (by decide) (by decide) h.g, fw (o := 968) (by decide) (by decide) h.prog,
      fw (o := 1000) (by decide) (by decide) h.counts, fw (o := 992) (by decide) (by decide) h.rows,
      fw (o := 64) (by decide) (by decide) h.inTask, fw (o := 744) (by decide) (by decide) h.zero,
      fw (o := 984) (by decide) (by decide) h.mask, fw (o := 432) (by decide) (by decide) h.anon⟩
  exact ⟨nb, σ', tb', {
    ran := {
      base := ⟨⟨hpc, ho.rsp⟩, ho.df, hsaved, by rw [← List.append_assoc]; exact hS⟩
      pass := L.launch.pass
      passE := L.launch.passE
      site := ⟨P, l', hsite⟩
      slots := hslots
      ran := ⟨ob, pg, obl, hsegs⟩
      ownLive := fun b hb ↦ by
        have hl : b ∈ σ'.live := (List.mem_append.mp hb).elim (fun hb ↦ J.live b (hso.live_of_lv (List.mem_append_right bl hb))) fun hb ↦ ((hnb b).mp hb).1
        exact ⟨hl, (hla.2.2 b hl).2.2.2.2.1⟩ }
    rbx := ho.rbx.trans hbx
    outs := ⟨ob, pg, obl, hsegs, hrk, hcounts⟩
    counts := hcnt }, ⟨P, l', hsite, fun hr ↦ PoolHeld.reach ⟨hfit hr, hw⟩ hso J.reach⟩, fun hls ↦ hls.kept (.of_same fun q hq ↦ Ag.objs _ (mem_obj c) q hq), ⟨pg, obl, hsegs⟩, hrk.keep.outVec.2⟩

/-- **Each output holds the model's segment**, at a cut that holds the segments' results, for the segments' run of the model. -/
theorem ran_slots {σ' : RtState} {tb' : Option GPowHdr} {bl own : List Region} {st' : MachineState} {pg : Nat → BitVec 64} {obl : Nat → List Region}
    (hR : Merge.AtRan c s t yp p n es' bl own σ' tb' st') (hS : RanSegs c yp p n ob pg obl own st'.data.dmem) {s' : WalkState GPow} {gs : List ProverAsm.Model.Segments.SegOut}
    (hrun : ProverAsm.Model.Segments.RunSegs (ProverAsm.Model.Segments.segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) :
    ∀ i g, gs[i]? = some g → SegRun.SlotAt st'.data.dmem (slot ob i) (some g) := by
  intro i g hg
  obtain ⟨v, hv, hyp⟩ := hR.ran.pass
  obtain ⟨_, _, _, -, hK, -⟩ := hR.outs
  have hsz : c.plan.prog.size ≤ ProverAsm.Model.Execute.maxIndex := by
    obtain ⟨ph, hsh, -⟩ := hK.keep.env.1.shared
    have := c.K.shared_size _ _ _ _ _ hsh
    unfold ProverAsm.Model.Hints.maxIndex at this
    unfold ProverAsm.Model.Execute.maxIndex
    omega
  have hlen := ProverAsm.Model.Segments.RunSegs.length hrun
  have hi : i < segmentCount n c.threads := by
    have h1 := (List.getElem?_eq_some_iff.mp hg).1
    unfold Pass.bs at hlen
    rw [ProverAsm.Model.Segments.bounds_length] at hlen
    omega
  obtain ⟨⟨r, hw, hsl, -⟩, -⟩ := hS.2.2.2.2 i hi
  obtain ⟨x, g', hx, hg', -⟩ := ProverAsm.Model.Segments.runSegs_walk (ProverAsm.Model.Segments.ready_of_prep hv.prep) hsz hrun hi hw
  obtain rfl : g' = g := Option.some.inj (hg'.symm.trans hg)
  rw [hx] at hsl
  exact hsl

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_ran
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.ran_slots
