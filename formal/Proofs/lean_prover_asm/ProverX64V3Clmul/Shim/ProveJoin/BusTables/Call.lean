import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Shared
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Args
import ProverAsm.Heavy

/-!
# The entry of the table sumcheck, at the call

`table_call`: at the cut where `prove_execution` calls `table_sumcheck::prove`, with what it holds there (`BusNow`) and the array of the six inputs (`Done`), the callee's precondition and its bounds hold.

Each region of the arguments is in the frame or in a held block. Two regions in different blocks are apart. `col_place` says in which block a column is: a committed one in the stack's, at its placement; each other one in a block of its own.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier

set_option maxRecDepth 2000

/-- What the tags of the call name. -/
theorem tags_mem {heap : List (BitVec 64 × Nat)} {sta wid : Nat → Nat} {x : Tag} (h : x ∈ tags heap sta wid) :
    match x with
    | .heap c => c ∈ heap
    | .coeffs t | .prods t | .slice t => t < 6
    | .col c => ∃ t < 6, ∃ i < wid t, c = sta t + i
    | _ => True := by
  unfold tags at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons, List.mem_map] at h
      rcases h with rfl | rfl | ⟨c, hc, rfl⟩
      exacts [trivial, trivial, hc]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> trivial
  · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
    have ht := List.mem_range.mp ht
    simp only [List.mem_cons, List.mem_map, List.mem_range] at h
    rcases h with rfl | rfl | rfl | ⟨i, hi, rfl⟩
    exacts [ht, ht, ht, ⟨t, ht, i, hi, rfl⟩]

/-- Blocks that are each named once have different addresses, if an address has one block. -/
theorem named_nodup {own : List (BitVec 64 × Nat)} {A : List (BitVec 64)} (h : Named own A) (ha : ∀ c ∈ own, ∀ c' ∈ own, c.1 = c'.1 → c = c') : A.Nodup := by
  obtain ⟨bl, rfl, hn, hb⟩ := h
  exact List.Nodup.map_on (fun x hx y hy e ↦ ha x (hb x hx) y (hb y hy) e) hn

/-- The blocks of two tables are others. -/
theorem input_blocks {L : LoopIn} {g : Nat → Bufs3} (h : (inputBlocks L g 6).Nodup) : ∀ t < 6, ∀ t' < 6, ∀ c, c ∈ formBlocks (g t).cp (L.wid t) (g t).pp (g t).cap → c ∈ formBlocks (g t').cp (L.wid t') (g t').pp (g t').cap → t = t' := by
  obtain ⟨-, h⟩ := List.nodup_flatMap.mp h
  have key : ∀ t t', t < t' → t' < 6 → ∀ c, c ∈ formBlocks (g t).cp (L.wid t) (g t).pp (g t).cap → c ∈ formBlocks (g t').cp (L.wid t') (g t').pp (g t').cap → False := fun t t' hlt ht' c hc hc' ↦ by
    have := List.pairwise_iff_getElem.mp h t t' (by simp; omega) (by simpa using ht') hlt
    simp only [List.getElem_range] at this
    exact this hc hc'
  intro t ht t' ht' c hc hc'
  rcases Nat.lt_trichotomy t t' with hlt | e | hlt
  exacts [(key t t' hlt ht' c hc hc').elim, e, (key t' t hlt ht c hc' hc).elim]

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own rest bus : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData}
  {x : ProverAsm.Statement.Input} {W : Witness} {z : List E × E} {a : BalanceArgs} {s : BusState} {heap : TranscriptTier.PsHeap} {b : LiveBlocks} {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb : BitVec 64}

/-- An address is that of one held block. -/
theorem Cut.addr (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) {c c' : BitVec 64 × Nat} (hc : c ∈ own) (hc' : c' ∈ own) (e : c.1 = c'.1) : c = c' :=
  own_eq C.start hc hc' (ProverAsm.Runtime.inRange_self (a := c.1) (own_live C.start hc).2.2.2.2.1) (by rw [e]; exact ProverAsm.Runtime.inRange_self (a := c'.1) (own_live C.start hc').2.2.2.2.1)

/-- **The place of a column**: a part of the stack's block, or a virtual column's own block. -/
theorem col_place (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) (V : BusValues W a s) (N : BusNow rest bus heap b T' x W z mx a s q stack bufs zb m) (hsub : ∀ c ∈ rest, c ∈ own)
    {i : Nat} (hi : i < a.cols.length) (h0 : 0 < (a.cols.getD i []).length) : ∃ p : Place, p.Ok own ∧ p.reg (xf mx) = (a.colBufs.getD i 0, 8 * (a.cols.getD i []).length) ∧
      (∀ pl, W.layout.placements.getD i none = some pl → ∃ c ∈ rest, c.1 = q ∧ p = ⟨some c, 8 * pl.index, 8 * 2 ^ pl.variableCount⟩) ∧
      (W.layout.placements.getD i none = none → ∃ c ∈ b.columns, c.1 = a.colBufs.getD i 0 ∧ p = ⟨some c, 0, 8 * (a.cols.getD i []).length⟩) := by
  obtain ⟨_, _, _, hW⟩ := V.honest
  obtain ⟨c1, c2⟩ := col_at N.after.views N.after.data.2 N.after.commitment hW hi
  cases hp : W.layout.placements.getD i none with
  | some pl =>
    obtain ⟨c, hc, hq, e1, e2, e3⟩ := c1 pl hp
    refine ⟨⟨some c, 8 * pl.index, 8 * 2 ^ pl.variableCount⟩, ⟨Nat.mul_pos (by decide) (Nat.two_pow_pos _), hsub c hc, e3⟩, ?_, fun pl' e ↦ ?_, fun e ↦ absurd e (by simp)⟩
    · rw [e1, e2]
      rfl
    · obtain rfl := Option.some.inj e
      exact ⟨c, hc, hq, rfl⟩
  | none =>
    obtain ⟨c, hc, e, hn⟩ := (c2 hp).resolve_left (by omega)
    obtain ⟨⟨n, hm⟩, -⟩ := N.live.virtual i hi hp
    have hm' : (a.colBufs.getD i 0#64, n) ∈ rest := N.live.held.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hm))))
    obtain rfl : c = (a.colBufs.getD i 0#64, n) := C.addr (hsub _ hc) (hsub _ hm') e
    refine ⟨⟨some _, 0, 8 * (a.cols.getD i []).length⟩, ⟨by show 0 < 8 * _; omega, hsub _ hc, by rw [Nat.zero_add]; exact hn⟩, ?_, fun pl' e ↦ absurd e (by simp), fun _ ↦ ⟨_, hm, rfl, rfl⟩⟩
    show (a.colBufs.getD i 0#64 + BitVec.ofNat 64 0, _) = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl

variable {ps : PsArgs} {P : Nat → BitVec 64} {pow arr : BitVec 64} {g : Nat → Bufs3}

/-- **Each region of the call is at a place, and any two are apart.** -/
theorem call_regions (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 m) (V : BusValues W a s) (N : BusNow rest bus ps.heap b T' x W z mx a s q stack bufs zb m) (xi : E)
    (hown : own = (arr, 576) :: (inputBlocks (busLoop a s xi P b pow) g 6 ++ rest)) (D : Done (busLoop a s xi P b pow) arr g 6 m.dmem)
    (hP : TranscriptTier.ProverStateAt σ' m.dmem (xf mx 960) ps.sponge ps.proof ps.openings ps.heap) (hh : ∀ c ∈ ps.heap.blocks, c ∈ rest) (hsep : ∀ c ∈ ps.heap.blocks, c ∉ ps.heap.proof.block 1 → c ∉ bus) (hbq : ∀ c ∈ bus, c.1 ≠ q)
    (r1 : reg m .rdi = xf mx 1712) (r2 : reg m .rsi = arr) (hz : Held bus (reg m .rdx) (24 * s.point.length)) (hz0 : 0 < s.point.length) (hzv : VecAt m.dmem (xf mx 504) (reg m .rdx) s.point.length) (r5 : reg m .r8 = xf mx 960) :
    (∀ r ∈ (callArgs a s xi b g ps).regions m, ∃ p : Place, p.Ok own ∧ r = p.reg (xf mx)) ∧ ((callArgs a s xi b g ps).regions m).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have h := C.start
  have hsub : ∀ c ∈ rest, c ∈ own := fun c hc ↦ hown ▸ List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  have nd := own_nodup h
  rw [hown] at nd
  obtain ⟨nA, nd⟩ := List.nodup_cons.mp nd
  obtain ⟨nI, nR, nIR⟩ := List.nodup_append.mp nd
  have addr : ∀ c ∈ rest, ∀ c' ∈ rest, c.1 = c'.1 → c = c' := fun c hc c' hc' e ↦ C.addr (hsub c hc) (hsub c' hc') e
  obtain ⟨l1, l2, l3, l4⟩ := N.live.held
  have n210 := V.blocks.2.2.2
  have hsl : (b.slices, 16 * a.cols.length) ∈ b.all a.cols.length := List.mem_cons_of_mem _ List.mem_cons_self
  have hco : ∀ c ∈ b.columns, c ∈ b.all a.cols.length := fun c hc ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hc)))
  have tk1 : ∀ c ∈ ps.heap.blocks, c ∈ takenLater rest ps.heap bufs q zb mx m := fun c hc ↦ List.mem_append_left _ (List.mem_append_left _ hc)
  have tk2 : ∀ c ∈ rest, c.1 = q → c ∈ rest.filter fun c ↦ c.1 = q ∨ c.1 = zb := fun c hc e ↦ List.mem_filter.mpr ⟨hc, by simp [e]⟩
  have tk3 : ∀ c ∈ rest, c.1 = q → c ∈ takenLater rest ps.heap bufs q zb mx m := fun c hc e ↦ List.mem_append_right _ (tk2 c hc e)
  obtain ⟨tn1, -, tn2⟩ := List.nodup_append.mp l3
  have nh : ps.heap.blocks.Nodup := (List.nodup_append.mp tn1).1
  -- the point's block
  obtain ⟨zc, hzc, ez, hzn⟩ := hz.resolve_left (by omega)
  have hzr := (N.sub zc hzc).1
  have f02 : ∀ c ∈ ps.heap.blocks, c ≠ zc := fun c hc e ↦ by
    subst e
    by_cases hpb : c ∈ ps.heap.proof.block 1
    · have hd := named_nodup N.held.drops fun c hc c' hc' e ↦ addr c (N.sub c hc).1 c' (N.sub c' hc').1 e
      obtain ⟨-, ⟨⟨w1, w2, -, -⟩, -⟩, -⟩ := hP
      unfold TranscriptTier.VecHdr.block at hpb
      split at hpb
      · exact absurd hpb List.not_mem_nil
      rename_i hcap
      have ec := List.mem_singleton.mp hpb
      have m1 : c.1 ∈ proofFree m.dmem (xf mx 960) := by
        unfold proofFree ProverX64V3Clmul.DropGlue.vecFree
        have z0 : ProverAsm.Model.End.fieldOf m.dmem (off (xf mx 960) TranscriptTier.proofOff) 0 = ps.heap.proof.cap.toNat := by
          have := w1.2
          unfold ProverAsm.Model.End.fieldOf
          simpa using this
        have z1 : ProverX64V3Clmul.DropGlue.ptrOf m.dmem (off (xf mx 960) TranscriptTier.proofOff) 1 = ps.heap.proof.ptr := by
          have : ProverAsm.Model.End.fieldOf m.dmem (off (xf mx 960) TranscriptTier.proofOff) 1 = ps.heap.proof.ptr.toNat := w2.2
          unfold ProverX64V3Clmul.DropGlue.ptrOf
          rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [z0, z1, ite_eq_right (show ¬ ps.heap.proof.cap.toNat = 0 from fun e ↦ hcap (BitVec.eq_of_toNat_eq e)), ec]
        exact List.mem_singleton.mpr rfl
      have m2 : c.1 ∈ busFree m.dmem (xf mx 480) := by
        unfold busFree
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [show off (xf mx 480) 24 = xf mx 504 from (xf_add mx 480 24).symm, ez]
        obtain ⟨cap, v1, v2, -, v4, -⟩ := hzv
        have z0 : ProverAsm.Model.End.fieldOf m.dmem (xf mx 504) 0 = cap := by
          have := (ProverAsm.Bus.X64.wordAt_of_usizeAt v1).2
          unfold ProverAsm.Model.End.fieldOf
          simpa using this
        have z1 : ProverX64V3Clmul.DropGlue.ptrOf m.dmem (xf mx 504) 1 = reg m .rdx := by
          have : ProverAsm.Model.End.fieldOf m.dmem (xf mx 504) 1 = (reg m .rdx).toNat := (ProverAsm.Bus.X64.wordAt_of_usizeAt v2).2
          unfold ProverX64V3Clmul.DropGlue.ptrOf
          rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        unfold ProverX64V3Clmul.DropGlue.vecFree
        rw [z0, z1, ite_eq_right (by omega)]
        exact List.mem_singleton.mpr rfl
      exact (List.nodup_append.mp hd).2.2 _ m1 _ m2 rfl
    · exact hsep c hc hpb hzc
  -- the places
  have colp : ∀ c, ∃ p : Place, c < a.cols.length → 0 < (a.cols.getD c []).length → p.Ok own ∧ p.reg (xf mx) = (a.colBufs.getD c 0, 8 * (a.cols.getD c []).length) ∧
      (∀ pl, W.layout.placements.getD c none = some pl → ∃ e ∈ rest, e.1 = q ∧ p = ⟨some e, 8 * pl.index, 8 * 2 ^ pl.variableCount⟩) ∧
      (W.layout.placements.getD c none = none → ∃ e ∈ b.columns, e.1 = a.colBufs.getD c 0 ∧ p = ⟨some e, 0, 8 * (a.cols.getD c []).length⟩) := fun c ↦ by
    by_cases h1 : c < a.cols.length ∧ 0 < (a.cols.getD c []).length
    · obtain ⟨p, hp⟩ := col_place C V N hsub h1.1 h1.2
      exact ⟨p, fun _ _ ↦ hp⟩
    · exact ⟨⟨none, 0, 0⟩, fun h2 h3 ↦ absurd ⟨h2, h3⟩ h1⟩
  choose Pc hPc using colp
  have col0 : ∀ t < 6, ∀ i < widthOf t, staOf t + i < a.cols.length ∧ 0 < (a.cols.getD (staOf t + i) []).length ∧ 6 ≤ staOf t + i := fun t ht i hi ↦ by
    have h1 := (V.span ht).2
    have h2 := (widths.1 t ht).2.2
    have h2 : 6 ≤ staOf t := h2
    exact ⟨by omega, by rw [V.column ht hi]; exact Nat.two_pow_pos _, by omega⟩
  let Pl : Tag → Place := fun
    | .res => ⟨none, 1712, 24⟩
    | .ps => ⟨none, 960, 288⟩
    | .heap c => ⟨some c, 0, c.2⟩
    | .arr => ⟨some (arr, 576), 0, 576⟩
    | .point => ⟨some zc, 0, 24 * s.point.length⟩
    | .coeffs t => ⟨some ((g t).cp, 24 * widthOf t), 0, 24 * widthOf t⟩
    | .prods t => ⟨some ((g t).pp, 40 * (g t).cap), 0, 40 * (inputForm a s xi t).prods.length⟩
    | .slice t => ⟨some (b.slices, 16 * a.cols.length), 16 * staOf t, 16 * widthOf t⟩
    | .col c => Pc c
  have memI : ∀ t < 6, ∀ c ∈ formBlocks (g t).cp (widthOf t) (g t).pp (g t).cap, c ∈ inputBlocks (busLoop a s xi P b pow) g 6 := fun t ht c hc ↦ List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hc⟩
  have prodm : ∀ t < 6, ((g t).pp, 40 * (g t).cap) ∈ formBlocks (g t).cp (widthOf t) (g t).pp (g t).cap ∧ (inputForm a s xi t).prods.length ≤ (g t).cap := fun t ht ↦ by
    have h1 := (D t ht).2.fits
    rw [busLoop_sum] at h1
    have h2 := (V.form xi ht).2.2.1
    refine ⟨List.mem_cons_of_mem _ ?_, h1⟩
    unfold prodBlock
    rw [ite_eq_right (by omega)]
    exact List.mem_singleton.mpr rfl
  have inOwn : ∀ c ∈ inputBlocks (busLoop a s xi P b pow) g 6, c ∈ own := fun c hc ↦ hown ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hc)
  have hok : ∀ t ∈ tags ps.heap.blocks staOf widthOf, (Pl t).Ok own := fun t ht ↦ by
    have hm := tags_mem ht
    cases t with
    | res => exact ⟨show 0 < 24 by decide, show 1712 + 24 ≤ 2888 by decide⟩
    | ps => exact ⟨show 0 < 288 by decide, show 960 + 288 ≤ 2888 by decide⟩
    | heap c => exact ⟨(own_live h (hsub c (hh c hm))).2.2.2.2.1, hsub c (hh c hm), (Nat.zero_add _).le⟩
    | arr => exact ⟨show 0 < 576 by decide, hown ▸ List.mem_cons_self, le_rfl⟩
    | point => exact ⟨show 0 < 24 * s.point.length by omega, hsub _ hzr, (Nat.zero_add _).le.trans hzn⟩
    | coeffs t => exact ⟨show 0 < 24 * widthOf t from Nat.mul_pos (by decide) (V.span hm).1, inOwn _ (memI t hm _ List.mem_cons_self), (Nat.zero_add _).le⟩
    | prods t => exact ⟨show 0 < 40 * _ from Nat.mul_pos (by decide) (V.form xi hm).2.2.1, inOwn _ (memI t hm _ (prodm t hm).1), (Nat.zero_add _).le.trans (Nat.mul_le_mul_left _ (prodm t hm).2)⟩
    | slice t =>
      have h1 := V.span (s := s) hm
      exact ⟨show 0 < 16 * widthOf t by omega, hsub _ (l1 _ hsl), show 16 * staOf t + 16 * widthOf t ≤ 16 * a.cols.length by omega⟩
    | col c =>
      obtain ⟨t, h6, i, hi, rfl⟩ := hm
      obtain ⟨c1, c2, -⟩ := col0 t h6 i hi
      exact (hPc _ c1 c2).1
  have heq : (callArgs a s xi b g ps).regions m = (tags ps.heap.blocks staOf widthOf).map fun t ↦ (Pl t).reg (xf mx) := by
    have zr : ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y := fun y ↦ BitVec.add_zero y
    refine regions_tags V xi (N.after.views.1.trans N.after.views.2.1.symm) (R := fun t ↦ (Pl t).reg (xf mx)) (by rw [r1]; rfl) (by rw [r5]; rfl) (fun c ↦ congrArg (·, c.2) (zr c.1)) (by rw [r2]; exact congrArg (·, 576) (zr arr)) ?_ (fun t ht ↦ ⟨?_, ?_, rfl⟩) fun t ht i hi ↦ ?_
    · rw [← ez]; exact congrArg (·, 24 * s.point.length) (zr zc.1)
    · exact congrArg (·, 24 * widthOf t) (zr (g t).cp)
    · exact congrArg (·, 40 * (inputForm a s xi t).prods.length) (zr (g t).pp)
    · obtain ⟨c1, c2, -⟩ := col0 t ht i hi
      exact (hPc _ c1 c2).2.1
  -- the classes of the blocks
  let Q : Nat → BitVec 64 × Nat → Prop := fun i c ↦ match i with
    | 0 => c ∈ ps.heap.blocks
    | 1 => c = (arr, 576)
    | 2 => c = zc
    | 3 => c ∈ inputBlocks (busLoop a s xi P b pow) g 6
    | 4 => c = (b.slices, 16 * a.cols.length)
    | 5 => c ∈ rest ∧ c.1 = q
    | 6 => c ∈ b.columns
    | _ => False
  have arrR : ∀ c ∈ rest, c ≠ (arr, 576) := fun c hc e ↦ nA (e ▸ List.mem_append_right _ hc)
  have coR : ∀ c ∈ b.columns, c ∈ rest := fun c hc ↦ l1 c (hco c hc)
  have IR : ∀ c ∈ inputBlocks (busLoop a s xi P b pow) g 6, c ∈ rest → False := fun c hc hc' ↦ nIR c hc c hc' rfl
  have busL : zc ∉ b.all a.cols.length := (N.sub zc hzc).2.1
  have slco : (b.slices, 16 * a.cols.length) ∉ b.columns := fun hx ↦ (List.nodup_cons.mp (List.nodup_cons.mp l2).2).1 (List.mem_append_left _ (List.mem_append_right _ hx))
  have dis : ∀ i j c, i < j → Q i c → Q j c → False := by
    intro i j c hij hi hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | j
    · omega
    · obtain rfl : i = 0 := by omega
      exact arrR c (hh c hi) hj
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [f02 c hi hj, arrR zc hzr (hj.symm.trans hi)]
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      exacts [IR c hj (hh c hi), nA (List.mem_append_left _ ((show c = _ from hi) ▸ hj)), IR c hj ((show c = _ from hi) ▸ hzr)]
    · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      exacts [l4 c (tk1 c hi) ((show c = _ from hj) ▸ hsl), arrR c ((show c = _ from hj) ▸ l1 _ hsl) hi, busL ((show c = zc from hi) ▸ (show c = _ from hj) ▸ hsl), IR c hi ((show c = _ from hj) ▸ l1 _ hsl)]
    · obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      exacts [tn2 c (List.mem_append_left _ hi) c (tk2 c hj.1 hj.2) rfl, arrR c hj.1 hi, hbq zc hzc ((show c = zc from hi) ▸ hj.2), IR c hi hj.1, l4 c (tk3 c hj.1 hj.2) ((show c = _ from hi) ▸ hsl)]
    · obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      exacts [l4 c (tk1 c hi) (hco c hj), arrR c (coR c hj) hi, busL ((show c = zc from hi) ▸ hco c hj), IR c hi (coR c hj), slco ((show c = _ from hi) ▸ hj), l4 c (tk3 c hi.1 hi.2) (hco c hj)]
    · exact hj
  let Kc : Nat → Option (BitVec 64 × Nat) → Prop := fun i y ↦ match i with
    | 0 => y = none
    | i + 1 => ∃ c, y = some c ∧ Q i c
  have hd : ∀ i j y, Kc i y → Kc j y → i = j := by
    have lt : ∀ i j y, i < j → Kc i y → Kc j y → False := by
      intro i j y hij hi hj
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain ⟨c, rfl, hj⟩ := hj
      cases i with
      | zero => exact Option.some_ne_none c hi
      | succ i =>
        obtain ⟨c', e, hi⟩ := hi
        obtain rfl := Option.some.inj e
        exact dis i j c (by omega) hi hj
    intro i j y hi hj
    rcases Nat.lt_trichotomy i j with hlt | e | hlt
    exacts [(lt i j y hlt hi hj).elim, e, (lt j i y hlt hj hi).elim]
  let com : Nat → Bool := fun c ↦ (W.layout.placements.getD c none).isSome
  have hK : ∀ t, t ∈ tags ps.heap.blocks staOf widthOf → Kc (t.cls com) (Pl t).box := fun t ht ↦ by
    have hm := tags_mem ht
    cases t with
    | res => exact (rfl : (none : Option (BitVec 64 × Nat)) = none)
    | ps => exact (rfl : (none : Option (BitVec 64 × Nat)) = none)
    | heap c => exact ⟨c, rfl, hm⟩
    | arr => exact ⟨_, rfl, rfl⟩
    | point => exact ⟨_, rfl, rfl⟩
    | coeffs t => exact ⟨_, rfl, memI t hm _ List.mem_cons_self⟩
    | prods t => exact ⟨_, rfl, memI t hm _ (prodm t hm).1⟩
    | slice t => exact ⟨_, rfl, rfl⟩
    | col c =>
      obtain ⟨t, h6, i, hi, rfl⟩ := hm
      obtain ⟨c1, c2, -⟩ := col0 t h6 i hi
      obtain ⟨-, -, k1, k2⟩ := hPc _ c1 c2
      cases hp : W.layout.placements.getD (staOf t + i) none with
      | some pl =>
        obtain ⟨e, he, hq, e2⟩ := k1 pl hp
        have e1 : Tag.cls com (.col (staOf t + i)) = 6 := by show (if com (staOf t + i) then 6 else 7) = 6; rw [show com (staOf t + i) = true by show Option.isSome _ = true; rw [hp]; rfl]; rfl
        rw [e1]
        exact ⟨e, by show (Pc _).box = _; rw [e2], he, hq⟩
      | none =>
        obtain ⟨e, he, -, e2⟩ := k2 hp
        have e1 : Tag.cls com (.col (staOf t + i)) = 7 := by show (if com (staOf t + i) then 6 else 7) = 7; rw [show com (staOf t + i) = false by show Option.isSome _ = false; rw [hp]; rfl]; rfl
        rw [e1]
        exact ⟨e, by show (Pc _).box = _; rw [e2], he⟩
  have bi : ∀ t < 6, ∀ t' < 6, ∀ c, c ∈ formBlocks (g t).cp (widthOf t) (g t).pp (g t).cap → c ∈ formBlocks (g t').cp (widthOf t') (g t').pp (g t').cap → t = t' := input_blocks nI
  have hs : ∀ x ∈ tags ps.heap.blocks staOf widthOf, ∀ y ∈ tags ps.heap.blocks staOf widthOf, x ≠ y → (Pl x).Sep (Pl y) := fun x hx y hy hne ↦ by
    refine tags_sep (P := Pl) (com := com) (K := Kc) (ok := (· ∈ tags ps.heap.blocks staOf widthOf)) hK hd (.inr (.inr (show 960 + 288 ≤ 1712 by decide))) (fun c c' _ _ hne ↦ .inl fun e ↦ hne (Option.some.inj e)) (fun t t' ht ht' ↦ .inl fun e ↦ ?_) (fun t t' ht ht' hne ↦ .inl fun e ↦ ?_)
      (fun t t' ht ht' hne ↦ .inl fun e ↦ ?_) (fun t t' ht ht' hne ↦ ?_) (fun c c' hc hc' hne hcom ↦ ?_) hx hy hne
    · have ht := tags_mem ht
      have ht' := tags_mem ht'
      have e := Option.some.inj e
      obtain rfl := bi t ht t' ht' _ List.mem_cons_self (by rw [e]; exact (prodm t' ht').1)
      obtain ⟨n1, -⟩ := List.nodup_flatMap.mp nI
      have n1 := n1 t (List.mem_range.mpr ht)
      refine (List.nodup_cons.mp n1).1 ?_
      have h2 := (prodm t ht).2
      have h3 := (V.form xi ht).2.2.1
      unfold prodBlock
      rw [ite_eq_right (by omega)]
      exact List.mem_singleton.mpr e
    · exact hne (bi t (tags_mem ht) t' (tags_mem ht') _ List.mem_cons_self (by rw [Option.some.inj e]; exact List.mem_cons_self))
    · exact hne (bi t (tags_mem ht) t' (tags_mem ht') _ (prodm t (tags_mem ht)).1 (by rw [Option.some.inj e]; exact (prodm t' (tags_mem ht')).1))
    · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : staOf t + widthOf t ≤ staOf t' := widths.2 t (tags_mem ht) t' (tags_mem ht') hlt
        exact .inr (.inl (show 16 * staOf t + 16 * widthOf t ≤ 16 * staOf t' by omega))
      · have : staOf t' + widthOf t' ≤ staOf t := widths.2 t' (tags_mem ht') t (tags_mem ht) hlt
        exact .inr (.inr (show 16 * staOf t' + 16 * widthOf t' ≤ 16 * staOf t by omega))
    · obtain ⟨t, ht, i, hi, rfl⟩ := tags_mem hc
      obtain ⟨t', ht', i', hi', rfl⟩ := tags_mem hc'
      obtain ⟨c1, c2, c3⟩ := col0 t ht i hi
      obtain ⟨d1, d2, d3⟩ := col0 t' ht' i' hi'
      obtain ⟨-, -, k1, k2⟩ := hPc _ c1 c2
      obtain ⟨-, -, k1', k2'⟩ := hPc _ d1 d2
      have hcom : (W.layout.placements.getD (staOf t + i) none).isSome = (W.layout.placements.getD (staOf t' + i') none).isSome := hcom
      cases hp : W.layout.placements.getD (staOf t + i) none with
      | some pl =>
        cases hp' : W.layout.placements.getD (staOf t' + i') none with
        | none => rw [hp, hp'] at hcom; cases hcom
        | some pl' =>
          obtain ⟨_, _, _, hW⟩ := V.honest
          obtain ⟨-, -, -, -, h5, -⟩ := ProverAsm.Model.Witness.Columns.buildLayout_some (ProverAsm.Model.Orch.witness_buildLayout hW)
          have := placed_apart h5 c3 d3 hne hp hp'
          obtain ⟨e, -, -, e2⟩ := k1 pl hp
          obtain ⟨e', -, -, e2'⟩ := k1' pl' hp'
          show (Pc _).Sep (Pc _)
          rw [e2, e2']
          exact .inr (this.imp (fun h ↦ show 8 * pl.index + 8 * 2 ^ pl.variableCount ≤ 8 * pl'.index by omega) fun h ↦ show 8 * pl'.index + 8 * 2 ^ pl'.variableCount ≤ 8 * pl.index by omega)
      | none =>
        cases hp' : W.layout.placements.getD (staOf t' + i') none with
        | some pl' => rw [hp, hp'] at hcom; cases hcom
        | none =>
          obtain ⟨e, -, e1, e2⟩ := k2 hp
          obtain ⟨e', -, e1', e2'⟩ := k2' hp'
          have hba : a.colBufs.getD (staOf t + i) 0 ≠ a.colBufs.getD (staOf t' + i') 0 := by
            rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
            · exact (N.live.virtual _ d1 hp').2 _ hlt hp
            · exact ((N.live.virtual _ c1 hp).2 _ hlt hp').symm
          show (Pc _).Sep (Pc _)
          rw [e2, e2']
          exact .inl fun hx ↦ hba (by rw [← e1, ← e1', Option.some.inj hx])
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [heq] at hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨Pl t, hok t ht, rfl⟩
  · rw [heq]
    exact tags_apart C.boxes (tags_nodup nh fun t t' hlt ht' ↦ widths.2 t (by omega) t' ht' hlt) hok hs

/-- **The entry of the table sumcheck holds at the call.** -/
theorem table_call (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 m) (V : BusValues W a s) (N : BusNow rest bus ps.heap b T' x W z mx a s q stack bufs zb m) (xi : E)
    (hown : own = (arr, 576) :: (inputBlocks (busLoop a s xi P b pow) g 6 ++ rest)) (D : Done (busLoop a s xi P b pow) arr g 6 m.dmem)
    (hP : TranscriptTier.ProverStateAt σ' m.dmem (xf mx 960) ps.sponge ps.proof ps.openings ps.heap) (hg : ps.sponge.ground = none) (hpf : ps.proof.length < 2 ^ 32) (few : FewThreads T')
    (hh : ∀ c ∈ ps.heap.blocks, c ∈ rest) (hsep : ∀ c ∈ ps.heap.blocks, c ∉ ps.heap.proof.block 1 → c ∉ bus) (hbq : ∀ c ∈ bus, c.1 ≠ q)
    (r1 : reg m .rdi = xf mx 1712) (r2 : reg m .rsi = arr) (r3 : WordAt m.dmem (xf mx 512) 8 (reg m .rdx).toNat) (r4 : reg m .rcx = BitVec.ofNat 64 s.point.length) (r5 : reg m .r8 = xf mx 960) (hhu : HoleUnmapped m.dmem) :
    TableCall rt (S - 2944) σ' T' pool' wp' tb cell sc' (callArgs a s xi b g ps) m := by
  have H := C.home
  have h := C.start
  have hS := C.room
  have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
  obtain ⟨zp, ⟨hzv, hze⟩, hzh⟩ := N.held.point
  obtain rfl : zp = reg m .rdx := by
    obtain ⟨_, -, v2, -⟩ := hzv
    have := ProverAsm.Bus.X64.usizeAt_of_wordAt r3 (reg m .rdx).isLt
    rw [show xf mx 512 = off (xf mx 504) 8 from xf_add mx 504 8] at this
    exact BitVec.eq_of_toNat_eq (ProverAsm.Contract.Layout.usize_unique v2 this)
  have hz0 : 0 < s.point.length := by rw [V.point]; exact depth_pos _
  have hz1 : s.point.length < 2 ^ 64 := by rw [V.point]; exact Nat.lt_of_le_of_lt (depth_le V.bounded) (by decide)
  obtain ⟨hr, hp⟩ := call_regions C V N xi hown D hP hh hsep hbq r1 r2 hzh hz0 hzv r5
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := C.table_shared hr hp
  obtain ⟨z1, z2, z3, z4, z5⟩ := callArgs_sizes V xi b g ps
  have hsl : (b.slices, 16 * a.cols.length) ∈ own := hown ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (N.live.held.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have ls := own_live h hsl
  have la := own_live h (b := (arr, 576)) (hown ▸ List.mem_cons_self)
  have e1 : (rspOf m).toNat = (rspOf mx).toNat - 2944 := by rw [h.rsp]; exact H.sub (by omega)
  have hal : (rspOf mx).toNat % 16 = 8 := C.kept.frame.rule
  refine ⟨⟨C.kept.df, by omega, s1, C.kept.ready, fun i hi ↦ ?_, rfl, rfl, fun t ht ↦ ?_, z1, z2, ?_, hze, z3, ⟨by rw [r5]; exact hP, hg, s13⟩, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩, C.kept.tbs.1, few, hpf, z4, z5, hhu⟩
  · rw [r1, ← xf_add]
    exact h.stk_map H (H.xslot_stk (o := 1712 + i) (by omega))
  · rw [r2]
    have e1 : (callArgs a s xi b g ps).bufs.getD t default = callBufs a b g t := getD_range _ ht
    have e2 : (callArgs a s xi b g ps).ts.getD t default = callTable a s xi t := getD_range _ ht
    rw [e1, e2]
    exact input_at V xi ht D N.live.slices.2.2 N.live.aligned ls.2.2.1 ls.2.2.2.2.2 (by have := la.2.1; exact this)
  · rw [r4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz1]
    rfl

end

#guard_axioms call_regions
#guard_axioms table_call

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
