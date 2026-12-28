module

public import ProverAsm.Contract.Prove.LateBuild
public import ProverAsm.Contract.Prove.CommitMessage
import ProverAsm.Heavy

/-!
# From 118 to `At2656`

`at2656_of_build` gives all that `commit_chain` asks at 2656, from the state at 118, `BuildPre` there and the build's
end. So the link between the build and the commitment needs no premise on the machine but two facts on the linked file
(`CommitLink`, and that the end of `CLAIM_ONCE_VTABLE` does not wrap around).

A byte that is in no heap block, off the stack and the frame, and not held, is as it was over the build
(`At118.quiet`). The program's IV, the public input and the frame's slot `472` go that way.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Commit.X64.Ood.Entry (lateStat lendOff_build piBytes_len itR)
open ProverAsm.Commit.X64.Keep (OffHeap dispatchStatics threadStatics)
open ProverAsm.Contract.Transcript (ivAddr)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

@[expose] public section

theorem num_add {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt h]

/-- **The window's words fit in an allocation**: at most `2^28` rows of at most 64 words. -/
theorem CommitSizes.window [Kraken.Labels] {msg : List K} {m : MachineData} (h : CommitSizes msg m)
    (h4 : frameWord m 136 ≤ 4) : 8 * ProverAsm.Commit.X64.Keep.winWords m 0 < 2 ^ 63 := by
  have h1 : ProverAsm.Commit.X64.Keep.codeLogOf m ≤ 28 := by
    show frameWord m 1992 - 6 + frameWord m 136 ≤ 28
    have := h.logLe
    omega
  have h2 : ProverAsm.Commit.X64.Keep.rwOf m ≤ 64 := Nat.min_le_right _ _
  have h3 : 2 ^ (ProverAsm.Commit.X64.Keep.codeLogOf m - 0) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) h1
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.mul_le_mul h3 h2)) (by decide)

section
variable [Kraken.Labels] {rt : Runtime} {H : HoldSet} {S T : Nat} {σe σ σ1 σ2 : RtState}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {me mx d m1 m2 : MachineData} {o n unit : Nat}
  {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {a : BuildArgs} {lines' : Nat → BitVec 64 × Nat}
  {q : BitVec 64}

/-- A line of a scratch is in no byte that is off the heap. -/
theorem lines_off (hP : PoolReady σ1 T pool wp cell sc m1.dmem) (hq : ∀ b ∈ σ1.live, ¬ InRange b.1 b.2 q) {i : Nat}
    (hi : i < T) : ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := fun hx ↦ by
  by_cases h0 : 0 < (sc.lines i).2
  · exact hq _ ((hP.1.2.2.2.1 i hi).2.1 h0) hx
  · have : (lineBlock (sc.lines i)).2 = 0 := by
      show lineBytes * (sc.lines i).2 = 0
      rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero]
    unfold InRange at hx
    omega

/-- **A quiet byte over the build**: data memory at 118 in no heap block, off the stack, not held and not in the
frame's regions. It is as it was, none of the runtime's and in no live block. -/
theorem At118.quiet (h : At118 rt H me S σ T pool wp cell tb sc mx d σ1 m1)
    (hB : BuildPre rt S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2) (hm : (m1.dmem.get? q).isSome)
    (ho : OffHeap σ1 q) (hs : ¬ scratch m1 S q) (hF : ¬ H.F q) (hfr : ¬ InRegions (proveBuildLoc.frame m1) q) :
    m2.dmem.get? q = m1.dmem.get? q ∧ OffHeap σ2 q := by
  obtain ⟨_, -, -, -, -, -, hD, hk, -, -, hsame, -⟩ := hE
  have hP := h.warm.ready
  have htls : ∀ i < T, ¬ TlsByte sc i q := fun i hi hx ↦ hF (h.flat _ (.inr (.inr (.inr ⟨i, hi, hx⟩))))
  have hstat : ∀ l ∈ warmStatics, ¬ InRange (addrOf l.1) l.2 q := fun l hl hx ↦
    hF (h.flat _ (.inr (.inl ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, hx⟩)))
  have htk : ¬ InRegions a.taken q := fun ⟨b, hb, hx⟩ ↦
    ho.2 b (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hb)) hx
  have hC : Calm σ1 m1 T sc a.taken q := by
    refine ⟨⟨hm, ho.1⟩, fun ⟨r, hr, hx⟩ ↦ ?_, htk⟩
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact htls i hi (.inl hx)
    · obtain rfl := List.mem_singleton.mp hr
      exact lines_off hP ho.2 hi hx
  obtain ⟨⟨-, a2⟩, -, a4⟩ := hC.after hD hk
  refine ⟨hsame q ?_, a2, fun b hb hx ↦ ho.2 b (a4 b hb hx) hx⟩
  have hnone : ¬ (m1.dmem.get? q).isNone := ProverAsm.Runtime.not_none_of_some hm
  rintro ((hx | hx | hx | (hx | ⟨-, hx⟩) | (⟨i, hi, hx⟩ | hx | hx)) | hx | hx | hx | hx)
  · exact hs hx
  · exact ho.1 hx
  · exact hnone hx
  · exact hF (h.poolIn q (.inl hx))
  · rcases hx with (⟨i, h0, hi, hx | hx⟩ | ⟨l, hl, hx⟩) | ⟨i, h0, hi, hx⟩
    · exact hF (h.poolIn q (.inr ⟨i, h0, hi, hx⟩))
    · exact htls i hi (.inr (.inr ⟨h0, hx⟩))
    · exact hstat l (List.mem_append_right _ hl) hx
    · exact htls i hi (.inr (.inl hx))
  · rcases hx with hx | hx
    · exact htls i hi (.inl hx)
    · exact lines_off hP ho.2 hi hx
  · exact ho.1 hx
  · exact hnone hx
  · exact hF (h.flat _ (.inr (.inr (.inl hx))))
  · exact hfr hx
  · exact htk hx
  · exact hstat (gPowTablesLabel, 56) (by simp [warmStatics]) hx

/-- The static data that `LendOff` speaks of is held. -/
theorem lateStat_flat (ht : sc.tbs 0 = tb) (hq : InRegions (lateStat sc) q ∨ ThreadRo q) : WarmFlat tb T sc q := by
  have hstat : ∀ {l : Label × Nat} {r : BitVec 64 × Nat}, l ∈ warmStatics → r.1 = addrOf l.1 → r.2 ≤ l.2 →
      InRange r.1 r.2 q → WarmFlat tb T sc q := fun {l r} hl h1 h2 hx ↦
    .inr (.inl ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, by rw [h1] at hx; exact Nat.lt_of_lt_of_le hx h2⟩)
  rcases hq with ⟨r, hr, hx⟩ | hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · refine .inr (.inr (.inl ?_))
      rw [← ht]
      exact hx
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl ⟨_, slot_fixed claim_mem, hx⟩
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · simp only [dispatchStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact hstat (l := (topologyLabel, 24)) (by simp [warmStatics]) rfl (show topoBytes ≤ 24 by decide) hx
            · exact hstat (l := (poolLabel, 16)) (by simp [warmStatics]) rfl (show poolStaticBytes ≤ 16 by decide) hx
            · exact hstat (l := (globalPanicCountLabel, 8)) (by simp [warmStatics]) rfl (Nat.le_refl _) hx
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
            exact hstat (List.mem_append_right _ hl) rfl (Nat.le_refl _) hx
        · exact .inl ⟨_, lateRo_fixed hr, hx⟩
  · exact .inl (threadRo_fixed hq)

/-- The heap block of the layout's placements at 118: the `Vec` at `72` of the layout. -/
def layoutVec (m1 : MachineData) : BitVec 64 × Nat := vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24

/-- **What is known of the build's arguments** at 118: they are those of a run of the executor, at the layout that the
code computed and that the model computes; the blocks of the run's trace are none that the warm set hides; and the
layout's placements are in a live block that is none of the run's. -/
def ArgsKnown (H : HoldSet) (d : MachineData) (σ1 : RtState) (m1 : MachineData) (a : BuildArgs) : Prop :=
  (∃ (prog : LeanIsaProgram) (κ : Nat) (img : MemoryImage κ) (steps : Array Step), RunRows prog img steps a ∧
    a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps)) ∧
  a.layout = proveLayoutOfLoc.layoutRs d ∧
  (∀ b ∈ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∉ H.L) ∧
  layoutVec m1 ∈ σ1.live ∧ layoutVec m1 ∉ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56)

/-- **The layout's placements at the build's end**: the build moves the layout's 208 bytes into the `Witness` and
leaves the placements' block live. -/
theorem placements_of_build (hB : BuildPre rt S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2) (hl : layoutVec m1 ∈ σ1.live)
    (hn : layoutVec m1 ∉ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56)) :
    ∃ p len, PlacementsAt S σ2 (traceBlocks m2.dmem (frameAt m2 536)) p len m2 := by
  obtain ⟨_, -, hr, -, -, -, hD, -, -, -, -, -, -, -, -, -, -, hsame, hlay, -⟩ := id hE
  obtain ⟨-, -, -, hrt, -, -, -, -, -, hat, -, hin, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hnw, hpl, -⟩ := id hB
  obtain ⟨-, -, -, -, -, -, -, ⟨p, ⟨cp, hv0, hv1, hv2, hle, -⟩, -⟩, -⟩ := id hat
  have h80 : off (off (proveBuildLoc.layout m1) 72) 8 = off (proveBuildLoc.layout m1) 80 := by
    unfold off
    rw [BitVec.add_assoc]
    rfl
  have h88 : off (off (proveBuildLoc.layout m1) 72) 16 = off (proveBuildLoc.layout m1) 88 := by
    unfold off
    rw [BitVec.add_assoc]
    rfl
  have hb : layoutVec m1 = (p, 24 * cp) := by
    unfold layoutVec vecBlock
    rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt hv0).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt hv1).2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hb' : vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24 = (p, 24 * cp) := hb
  rw [hb] at hl hn
  rw [hb'] at hnw hpl
  have h0 : 0 < 24 * cp := (hrt.2.2.1.2.2 _ hl).2.2.2.2.1
  have off1 := fun q (hq : InRange p (24 * cp) q) ↦ hin q (hpl q hq).1
  -- a word of the layout, moved into the `Witness`
  have mv : ∀ {o v : Nat}, o + 8 ≤ 208 → UsizeAt m1.dmem (off (proveBuildLoc.layout m1) o) v →
      UsizeAt m2.dmem (frameAt m2 (1896 + o)) v := fun {o v} ho h ↦ ⟨h.1, fun i hi ↦ by
    have hi8 : i < 8 := hi
    have h1 := hlay (o + i) (by omega)
    have e1 : off (proveBuildLoc.layout m1) (o + i) = off (proveBuildLoc.layout m1) o + BitVec.ofNat 64 i := by
      unfold off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e2 : off (proveBuildLoc.witness m1) (72 + (o + i)) = frameAt m2 (1896 + o) + BitVec.ofNat 64 i := by
      show rspOf m1 + BitVec.ofNat 64 1824 + BitVec.ofNat 64 (72 + (o + i)) =
        rspOf m2 + BitVec.ofNat 64 (1896 + o) + BitVec.ofNat 64 i
      rw [hr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 1824 + (72 + (o + i)) = 1896 + o + i by omega]
    rw [e1, e2] at h1
    exact h1.trans (h.2 i hi)⟩
  rw [h80] at hv1
  rw [h88] at hv2
  refine ⟨p, _, {
    block := ⟨cp, hle, hD.2.1 _ hl (fun hx ↦ ?_) fun hx ↦ hn (List.mem_append_left _ hx), fun hx ↦ ?_, hnw, ?_⟩
    ptrW := ProverAsm.Bus.X64.wordAt_of_usizeAt (mv (o := 80) (by decide) hv1)
    lenW := ProverAsm.Bus.X64.wordAt_of_usizeAt (mv (o := 88) (by decide) hv2) }⟩
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
    refine (off1 p (inRange_self h0)).2.2.2.2.1 ⟨lineBlock (sc.lines i), List.mem_flatMap.mpr ⟨i, hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩
    rw [he]
    exact inRange_self h0
  · refine hn (List.mem_append_right _ ?_)
    rw [← hsame]
    have e536 : proveBuildLoc.trace m1 = frameAt m2 536 := by
      show rspOf m1 + _ = rspOf m2 + _
      rw [hr]
    rw [e536]
    exact hx
  · rw [hr]
    refine Fragment.apart_of_disjoint h0 (Nat.succ_pos _) hnw ?_ fun q hq ↦ (off1 q hq).2.1
    have h0 := hrt.1.1
    have h1 := hrt.1.2.1
    unfold NoWrap
    rw [Fragment.sub_toNat h0]
    omega

omit [Kraken.Labels] in
/-- The stack and the frame, as one range. -/
theorem stack_split {m : MachineData} {q : BitVec 64}
    (h : InRange (rspOf m - BitVec.ofNat 64 S) (S + 2888) q) : scratch m S q ∨ Fragment.InFrag m 2888 q := by
  obtain ⟨i, hi, rfl⟩ := range_offset h
  by_cases hS : i < S
  · exact .inl (inRange_offset hS)
  · refine .inr ?_
    have e : rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i =
        Fragment.fragBase m + BitVec.ofNat 64 (i - S + 8) := by
      rw [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel]
      conv_lhs => rw [show i = S + (i - S) by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [e]
    exact inRange_offset (by omega)

/-- **The state at 2656**, from the state at 118, `BuildPre` there and the build's end. -/
theorem at2656_of_build (hS : 8 ≤ S) (h : CallImage proveImage σe tb o n unit R buf cap me) (htb : sc.tbs 0 = tb)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h1 : At118 rt H me S σ T pool wp cell tb sc mx d σ1 m1) (hk : ArgsKnown H d σ1 m1 a)
    (hB : BuildPre rt S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2)
    (hR : HeldTo me S σ2 T { sc with lines := lines' } m2) (hhole : HoleUnmapped m2.dmem)
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {x : PublicInput}
    (hprog : shimRepr.programAt mx.dmem (reg mx .rsi) program bl)
    (hpi : ∀ j < 6, fieldOf mx.dmem (reg mx .r8) j = (ProverAsm.Statement.publicInputWords x).getD j 0)
    (hmap : ∀ r ∈ lateObjs mx, Mapped mx.dmem r.1 r.2 ∧ NoWrap r.1 r.2)
    (hrate : 1 ≤ (reg mx .r9).toNat ∧ (reg mx .r9).toNat ≤ 4) :
    ∃ msg p len w, At2656 rt S σ2 T pool wp cell { sc with lines := lines' } msg
      (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
      (publicInputDigest x) p len w m2 := by
  obtain ⟨⟨prog, κ, img, steps, hrows, hl⟩, hlr, hhid, hvl, hvn⟩ := hk
  obtain ⟨bs, hrt, -, -, hregs, hslots, -, -, -, -, hmu⟩ := id h1.layout
  have h13 : reg m1 .r13 = reg mx .r9 := (hregs (.r13, fun m ↦ reg m .r9) (by simp [proveLayoutOfLoc])).trans
    (h1.head.args .r9 (by simp))
  have h12 : reg m1 .r12 = reg mx .rsi := (hregs (.r12, fun m ↦ reg m .rsi) (by simp [proveLayoutOfLoc])).trans
    (h1.head.args .rsi (by simp))
  have h8 : reg d .r8 = reg mx .r8 := h1.head.args .r8 (by simp)
  obtain ⟨msg, hL, hne⟩ := lateState_of_build hS h htb h1.warm hB hE hR hhole hrows hl (hlr ▸ hmu)
    (by rw [h13]; exact hrate)
  obtain ⟨_, -, hr, -, hregs2, -, hD, -, -, -, -, hfresh, htr, hlive, hreg, -, -, hsame, -, htab⟩ := id hE
  have hfr : ∀ k, frameAt m1 k = frameAt m2 k := fun k ↦ by
    unfold frameAt
    rw [hr]
  have e536 : proveBuildLoc.trace m1 = frameAt m2 536 := hfr 536
  rw [e536] at htr hlive hreg hsame htab
  obtain ⟨p, len, hpl⟩ := placements_of_build hB hE hvl hvn
  have hRt1 := hB.2.2.2.1
  have hF1 := hB.2.2.1
  have hreg0 : ∀ q, InRegions (proveBuildLoc.frame m1) q → Fragment.InFrag m1 2888 q := by
    rintro q ⟨r, hr, hx⟩
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    simp only [proveBuildLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact inFrag_slot (o := 0) (n := 472) (by decide) hi
    · exact inFrag_slot (o := 480) (n := 2408) (by decide) hi
  -- the bytes read again after the build
  have hlate : ∀ q, InRegions (lateObjs mx) q → m2.dmem.get? q = mx.dmem.get? q ∧ OffHeap σ2 q ∧
      ¬ InRange (rspOf m2 - BitVec.ofNat 64 S) (S + 2888) q := fun q hq ↦ by
    obtain ⟨b1, b2, b3, b4, b5⟩ := h1.late q hq
    obtain ⟨r, hr', hx⟩ := id hq
    have hm : (m1.dmem.get? q).isSome := by
      rw [b1]
      exact BarFix.mapped (hmap r hr').1 hx
    obtain ⟨c1, c2⟩ := h1.quiet hB hE hm b2 b3 b5 fun hx ↦ b4 (hreg0 q hx)
    refine ⟨c1.trans b1, c2, fun hx ↦ ?_⟩
    rw [hr] at hx
    exact (stack_split hx).elim b3 b4
  have hbytes : ∀ {r : BitVec 64 × Nat} {bs : List UInt8}, r ∈ lateObjs mx → bs.length = r.2 → BytesAt mx.dmem r.1 bs →
      BytesAt m2.dmem r.1 bs := fun hr hn hb i hi ↦
    ((hlate _ ⟨_, hr, inRange_offset (hn ▸ hi)⟩).1).trans (hb i hi)
  have hiv : ivAddr m2 = off (reg mx .rsi) 184 := by
    show reg m2 .rbp + 184#64 = _
    rw [show reg m2 .rbp = reg m1 .r12 from hregs2 (.rbp, fun m ↦ reg m .r12) (by simp [proveBuildLoc]), h12]
  have m0 : (off (reg mx .rsi) 184, 32) ∈ lateObjs mx := List.mem_cons_self
  have m8 : (reg mx .r8, 48) ∈ lateObjs mx := List.mem_cons_of_mem _ List.mem_cons_self
  -- the public input's address, at `472(%rsp)`
  have h472 : ProverAsm.Runtime.WordAt m2.dmem (frameAt m2 472) 8 (reg mx .r8).toNat := by
    have hw1 : ProverAsm.Runtime.WordAt m1.dmem (frameAt m1 472) 8 (reg mx .r8).toNat := by
      have := hslots (frameAt d 472, 8, (reg d .r8).toNat) (by simp [proveLayoutOfLoc])
      rwa [h8, show frameAt d 472 = frameAt m1 472 by unfold frameAt; rw [hrt.1]] at this
    rw [← hfr]
    refine hw1.of_agree fun i hi ↦ ?_
    have hin : Fragment.InFrag m1 2888 (frameAt m1 472 + BitVec.ofNat 64 i) :=
      inFrag_slot (o := 472) (n := 8) (by decide) hi
    have hnum : (frameAt m1 472 + BitVec.ofNat 64 i).toNat = (rspOf m1).toNat + 472 + i := by
      have := hF1.2.1
      unfold NoWrap at this
      have hsz : proveBuildLoc.frameBytes = 2888 := rfl
      rw [hsz] at this
      show (rspOf m1 + BitVec.ofNat 64 472 + BitVec.ofNat 64 i).toNat = _
      rw [ProverAsm.Runtime.add_ofNat_add, num_add (by omega)]
      omega
    refine (h1.quiet hB hE (hF1.isSome hRt1.1 hS hin) ⟨(hF1.byte hin).1, fun b hb hx ↦ ?_⟩ (fun hx ↦ ?_)
      (h1.frameOff _ hin) fun ⟨r, hr', hx⟩ ↦ ?_).1
    · exact Fragment.not_apart (hRt1.2.2.1.2.2 b hb).2.1 hF1.noWrap hx hin (hF1.stackOffLive b hb)
    · have h0 := hRt1.1.1
      have h01 := Fragment.sub_toNat (x := rspOf m1) (n := S) h0
      unfold scratch at hx
      rw [NativeRustcX64.Sym.inRange_iff (by have := (rspOf m1).isLt; omega), hnum] at hx
      omega
    · have := hF1.2.1
      unfold NoWrap at this
      have hsz : proveBuildLoc.frameBytes = 2888 := rfl
      rw [hsz] at this
      have hk : ∀ k ≤ 2888, (k < 2888 → (frameAt m1 k).toNat = (rspOf m1).toNat + k) := fun k _ hk ↦
        num_add (by omega)
      simp only [proveBuildLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · dsimp only at hx
        rw [NativeRustcX64.Sym.inRange_iff (by rw [hk 0 (by omega) (by omega)]; omega), hk 0 (by omega) (by omega),
          hnum] at hx
        omega
      · dsimp only at hx
        rw [NativeRustcX64.Sym.inRange_iff (by rw [hk 480 (by omega) (by omega)]; omega), hk 480 (by omega) (by omega),
          hnum] at hx
        omega
  -- the trace's blocks are off what is held
  have htb1 : ∀ b ∈ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ σ1.live := fun b hb ↦
    hB.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_right _ hb)
  have hoffF : ∀ q, InRegions (traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56)) q → ¬ H.F q :=
    fun q ⟨b, hb, hx⟩ hf ↦ h1.held.not_live (htb1 b hb) (hhid b hb) hf hx
  refine ⟨msg, p, len, reg mx .r8, {
    commit := hL.commitPre h hc hw
    start := hL.oodStart h htb
    trace := ⟨_, _, _, htr⟩
    regions := hreg
    lend := lendOff_build hB hr hD hlive (fun b hb ↦ ?_) hL.capLe hsame
      (fun q hq ↦ ⟨fun hx ↦ hoffF q hq (h1.poolIn q (.inl hx)), fun i h0 hi hx ↦
        hoffF q hq (h1.poolIn q (.inr ⟨i, h0, hi, hx⟩))⟩)
      fun q hq ↦ ⟨fun hx ↦ hoffF q hq (h1.flat q (lateStat_flat htb (.inl hx))), fun hx ↦
        hoffF q hq (h1.flat q (lateStat_flat htb (.inr hx)))⟩
    late := lateIn_of_bytes h hR ?_ ?_ (fun r hr' ↦ ?_) hL.rt hL.frame hS h472 hlive hpl
    msgNe := hne
    sizes := hL.sizes
    tables := htab }⟩
  · obtain ⟨⟨f1, f2, f3⟩, f4, -⟩ := hfresh b hb
    exact ⟨⟨f1, f2, fun i hi ↦ ⟨(f3 i hi).1.imp_right fun hx ↦ hx.imp_right False.elim, (f3 i hi).2⟩⟩, f4⟩
  · rw [hiv]
    exact hbytes m0 (ProverAsm.Commit.X64.Finish.length_digestBytes _) (iv_bytes hprog)
  · exact hbytes m8 (piBytes_len _) (pi_bytes (hmap _ m8).1 hpi)
  · have hr2 : r ∈ lateObjs mx := by
      rw [hiv] at hr'
      exact hr'
    exact ⟨(hmap r hr2).2, fun q hq ↦
      have hx := hlate q ⟨r, hr2, hq⟩
      ⟨hx.2.1.1, hx.2.1.2, hx.2.2⟩⟩

end

end

#guard_axioms At118.quiet
#guard_axioms at2656_of_build
#guard_axioms CommitSizes.window

end ProverAsm.Contract.Prove.EntryImage
