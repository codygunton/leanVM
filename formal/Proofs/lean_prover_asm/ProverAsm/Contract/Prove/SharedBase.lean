module

public import ProverAsm.Contract.Prove.StartAt118
public import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Contract.Prove.PlacedReady
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-! # The state at `prove_execution`'s entry in `cpu::prove`'s run, for each pool state

`pool_shared`: the held state (`WarmBaseAt`) for a pool that is ready there, or for one that is not set up. In the
second
case the process has no pool (`ColdAt`), and the caller's data are off the image (`ColdCaller`): both follow from what
`cpu::prove` gives at the call (`SharedEntry`). `ht`: `TOPOLOGY` is detected. `execute_with` does that before the call.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open LeanVM LeanVM.Prover

public section

variable [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop}
  {σ0 σs σ : RtState} {m0 ms mx : MachineData} {H : BitVec 64 → Prop} {S : Nat} {tb cell : BitVec 64}
  {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
  {ρ : Nat} {q : BitVec 64}

/-- **The call's objects are off the image**: what it fixes, its statics and the dispatcher's thread-locals. -/
theorem SharedEntry.obj_image [CallShape] (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 S σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    {o : BitVec 64 × Nat} (ho : o ∈ ([(reg mx .rdi, 296), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24),
      (reg mx .r8, 48)] : List (BitVec 64 × Nat))) (hx : InRange o.1 o.2 q) : ¬ InRegions (imageList tb) q := by
  obtain ⟨-, hsh, -, hsc, hrd, -⟩ := h
  have hfix : ∀ {q}, HeapByte Z σ0 m0 q → ¬ InRegions proveImageAll.fixed q := fun hx ↦ fixed_new himg.held hZ hx
  have hgotf : ∀ {q}, GotByte q → ¬ InRegions proveImageAll.fixed q := fun ⟨l, hl, hx⟩ ⟨r, hr, hq⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    exact himg.link.got r (List.mem_append_left _ hr) l hl i hi hq
  rintro ⟨r, hr, hq⟩
  unfold imageList at hr
  rw [List.append_assoc] at hr
  rcases List.mem_append.mp hr with hr | hr
  · have hq : InRegions proveImageAll.fixed q := ⟨r, hr, hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl
    · exact hfix (hsc.2 _ (.inr ⟨_, by simp, hx⟩)) hq
    · exact (hrd _ ⟨_, by simp, hx⟩).elim (hfix · hq) (hgotf · hq)
    · exact hfix (hsc.2 _ (.inr ⟨_, by simp, hx⟩)) hq
    · exact hfix (hsc.2 _ (.inr ⟨_, by simp, hx⟩)) hq
    · exact (hrd _ ⟨_, by simp, hx⟩).elim (hfix · hq) (hgotf · hq)
  · exact (hsh.2 q (.inl (image_shared himg.loader.scratch hsh.1 ⟨r, hr, hq⟩))).2 o ho hx

/-- **What a build with no pool asks of the caller** is what `cpu::prove` gives. -/
theorem SharedEntry.coldCaller [CallShape]
    (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 S σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hlive : ∀ r ∈ imageList tb, ∀ q, InRange r.1 r.2 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) :
    ColdCaller tb bl mx where
  reads := fun q hq ⟨o, ho, hx⟩ ↦ by
    rcases List.mem_append.mp ho with ho | ho
    · refine h.obj_image himg hZ (o := o) ?_ hx hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
      tauto
    · obtain ⟨r, hr, hq⟩ := hq
      obtain ⟨-, -, -, -, -, hl, -⟩ := h.1.1
      exact hlive r hr q hq o (hl o (List.mem_append_left _ (List.mem_append_left _ ho))) hx
  late := fun q ⟨r, hr, hq⟩ ⟨o, ho, hx⟩ ↦ by
    have hi : InRegions (imageList tb) q := by
      refine ⟨r, ?_, hq⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_right _ (prove_sub_all.writable hr))
      · exact List.mem_append_right _ (prove_sub_all.cells tb hr)
    simp only [lateObjs, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · refine h.obj_image himg hZ (o := (reg mx .rsi, 216)) (by simp) ?_ hi
      obtain ⟨i, hi', rfl⟩ := range_offset hx
      dsimp only at hi' ⊢
      rw [ProverAsm.Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega)
    · exact h.obj_image himg hZ (o := (reg mx .r8, 48)) (by simp) hx hi

/-- **The held state at `prove_execution`'s entry in `cpu::prove`'s run**, for each pool state, with the pool's places.
-/
theorem pool_shared [CallShape]
    (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (hpath : addrOf hrkPathError ≠ 0) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      GPowTablesAt σ mx.dmem ∧
      ProveExecutionHeldPre (warmHold σ tb T pool wp sc mx.dmem) callRepr XR rt (S + hF.P + 8) σ x program bl e ks ebl
        kbl ρ mx ∧
      (2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem) ∧ PoolGiven rt σ tb off bl mx sc cold ∧
      PoolPlaced σ T pool wp cell sc mx.dmem := by
  have W := h.callImage himg hZ
  have hRt := h.1.1.1
  have hla := hRt.2.2.1
  obtain ⟨H₁, H₂, ⟨⟨M, hr, hH₁⟩, -, hcw, -⟩, -, -, hH⟩ := h.2.1.1
  have hM : ∀ p, M p → H p := fun p hp ↦ (hH p).mpr (.inl ((hH₁ p).mpr (.inl hp)))
  have hlive : ∀ r ∈ imageList tb, Mapped mx.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧
      ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun r hr ↦
    let ⟨h1, h2⟩ := (List.mem_append.mp hr).elim (W.held.held r) (W.held.cells r)
    ⟨h1, fun q hq ↦ ⟨(h2 q hq).1, (h2 q hq).2.1⟩⟩
  rcases hr.pool with hc | ⟨T, pool, wp, sc, htb, hoff, hpr, hpl, hpm⟩
  swap
  · obtain ⟨h1, h2, h3⟩ := base_shared (cold := none) h himg hZ hu htb hoff hpr (fun p hp ↦ hM p (hpm p hp).1)
      fun i h0 hi ↦ by
        rw [← htb]
        exact fun hx ↦ (hpl (by omega)).cells i h0 hi _ hx (.inr (.inr (.inl rfl)))
    exact ⟨none, T, pool, wp, sc, h1, h2, h3, hpl, trivial, placed_of_ready hpr hpl hr.starts h2
      (fun p hp ↦ (hpm p hp).2) (W.imageLink hpath) htb (hoff ▸ W.loader.scratch)
      fun r hr q hq ↦ ((hlive r hr).2 q hq).2⟩
  obtain ⟨nt, hn, ht⟩ := ht
  obtain ⟨line, hsc, hline⟩ := hc.scratch
  subst hcw
  have hl := (W.imageLink hpath).prove
  have hcold : ColdAt proveImage rt σ tb off line mx := {
    run := ⟨hRt.2.1, hla, hRt.2.2.2.2.1⟩
    once := hc.once
    std := hc.std
    worker := hc.worker
    threads := hc.threads
    scratch := hsc
    panic := hr.panic
    random := hr.random
    file := W.file.of_sub prove_sub_all
    loader := ⟨fun l hl ↦ W.loader.got l (prove_sub_all.got hl), fun l hl ↦ W.loader.weak l (prove_sub_all.weak hl),
      fun l hl ↦ W.loader.tls l (prove_sub_all.tls hl), W.loader.scratch, W.loader.cxa⟩
    image := fun r hr ↦ hlive r ((List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ (prove_sub_all.all h))
      fun h ↦ List.mem_append_right _ (prove_sub_all.cells tb h))
    hole := h.2.2.2.1.1.holeUnmapped hu }
  have hcell : ∀ p, InRange (scratchCell tb off) scratchCellBytes p → H p := fun p hp ↦ by
    rw [scratchCell_obj W.loader.scratch] at hp
    exact image_shared W.loader.scratch h.2.1.1 ⟨_, List.mem_append_right _ (prove_sub_all.cells tb
      (List.mem_map.mpr ⟨(scratchDtpoffLabel, scratchCellBytes), by decide +kernel, rfl⟩)), hp⟩
  obtain ⟨h1, h2, h3⟩ := base_shared (cold := some nt) (T := 1) (pool := 0#64) (wp := 0#64)
    (sc := coldScratch tb off line) h himg hZ hu rfl rfl (hcold.noPool hl ht) (fun p hp ↦ by
      rcases hp with ⟨h2, -⟩ | ⟨r, hr, hx⟩ | ⟨i, hi, hx⟩ | ⟨h2, -⟩
      · omega
      · obtain ⟨i, -, hr⟩ := List.mem_flatMap.mp hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hcell p hx
        · obtain rfl := List.mem_singleton.mp hr
          exact hM p (hline p hx).1
      · rcases hx with hx | ⟨h0, -⟩
        · exact image_shared W.loader.scratch h.2.1.1 ⟨_, List.mem_append_right _ (prove_sub_all.cells tb
            (List.mem_map.mpr ⟨(workerIdDtpoffLabel, 8), by decide +kernel, rfl⟩)), hx⟩
        · omega
      · omega) fun i h0 hi ↦ by omega
  exact ⟨some nt, 1, 0#64, 0#64, _, h1, h2, h3, fun h ↦ absurd h (by decide),
    ⟨hn, line, rfl, hcold, h.coldCaller himg hZ fun r hr q hq ↦ ((hlive r hr).2 q hq).2⟩,
    hcold.placed hl (fun b hb ↦ gPow_live hr.tables hb) fun q hq ↦ (hline q hq).2⟩

end

#guard_axioms SharedEntry.obj_image
#guard_axioms SharedEntry.coldCaller
#guard_axioms pool_shared

end ProverAsm.Contract.Prove.EntryImage
