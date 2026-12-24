module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Mem

/-!
# A drop's calls

`call_step`: a call leaf, from a standard cut, of a callee that takes back blocks `ys` among the
live ones `L` (a drop of a part of the value, or `free` of one block), the leaf writing only the
return address. The callee's precondition is the caller's to state from `DropIn` at the call (the
callee's ranges `cr` inside the value or inside live blocks it does not free, `callee_in`) and the
bytes of the value and of the live blocks, as at the entry. Its postcondition is to give `DropOut`.
After the call the blocks `ys` are freed (`mem_drop`). `free_step` is `call_step` for `free`.
`ret_done`: the return, every block freed, is `DropOut`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (apart_symm inRange_nat nodup_of_apart apart_of_mem)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion Disjoint)

set_option Elab.async false

@[expose] public section

/-! ## Ranges inside others -/

/-- A range inside one of `os`, each not wrapping: its offset in it. -/
theorem Inside.toNat {os : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (h : Inside os b n)
    (hnw : ∀ o ∈ os, NoWrap o.1 o.2) (hn : 0 < n) :
    ∃ o ∈ os, ∃ j, j + n ≤ o.2 ∧ b.toNat = o.1.toNat + j := by
  obtain ⟨o, ho, j, hj, rfl⟩ := h
  have := hnw o ho
  unfold NoWrap at this
  exact ⟨o, ho, j, hj, toNat_add_ofNat _ _ (by omega)⟩

/-- A range inside one of `os` does not wrap. -/
theorem Inside.noWrap {os : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (h : Inside os b n)
    (hnw : ∀ o ∈ os, NoWrap o.1 o.2) (hn : 0 < n) : NoWrap b n := by
  obtain ⟨o, ho, j, hj, he⟩ := h.toNat hnw hn
  have := hnw o ho
  unfold NoWrap at this ⊢
  omega

/-- A range inside `o` is apart from what `o` is apart from. -/
theorem Inside.apart {os : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (h : Inside os b n)
    (hnw : ∀ o ∈ os, NoWrap o.1 o.2) (hn : 0 < n) {c : BitVec 64} {m : Nat}
    (hc : ∀ o ∈ os, Apart o.1 o.2 c m) : Apart b n c m := by
  obtain ⟨o, ho, j, hj, he⟩ := h.toNat hnw hn
  have := hc o ho
  unfold Apart at this ⊢
  omega

theorem Inside.mono {os os' : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (h : Inside os b n)
    (hs : ∀ o ∈ os, o ∈ os') : Inside os' b n := by
  obtain ⟨o, ho, j, hj, rfl⟩ := h
  exact ⟨o, hs o ho, j, hj, rfl⟩

/-- A byte of a range inside `os`. -/
theorem Inside.byte {os : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} (h : Inside os b n) {i : Nat}
    (hi : i < n) : ∃ o ∈ os, ∃ j < o.2, b + BitVec.ofNat 64 i = o.1 + BitVec.ofNat 64 j := by
  obtain ⟨o, ho, j, hj, rfl⟩ := h
  exact ⟨o, ho, j + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

/-! ## The callee's entry -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F : Nat} {σ0 : RtState} {rs xs : List (BitVec 64 × Nat)}
  {m0 : MachineData}

/-- **A callee's runtime precondition**, entered `F` bytes below the entry's RSP. -/
theorem callee_pre (h : DropIn rt S σ0 rs xs m0) (hSr : Sr + F ≤ S) {Fr L : List (BitVec 64 × Nat)}
    {σ : RtState} {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) (hk : Kept m0.dmem d.dmem)
    (hp : (L ++ Fr).Perm xs) (hrt : RtF rt σ0 m0 Fr σ d) : RtPre rt Sr σ d := by
  have hC := ctx h (F := F) (by omega)
  have hgo := hC.pre.2.2.2.2.2
  refine ⟨callee_stackOk hC hSr hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi h' => hgo l hl i hi (callee_stack hC hSr hd h').1⟩
  obtain ⟨hs, -⟩ := callee_stack hC hSr hd ha
  obtain ⟨hm, hn⟩ := stack_ok hC hs
  rcases rtF_own hp hrt ho with h' | h' | h'
  · exact hn h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm
  · exact (hC.xs a h').2.2 hs

/-- **The callee's `DropIn`**: its ranges `cr`, each inside the value or inside a live block it does
not free (`L'`), and the blocks `ys` it frees, among the live ones. -/
theorem callee_in (h : DropIn rt S σ0 rs xs m0) (hSr : Sr + F ≤ S) {Fr L L' ys : List (BitVec 64 × Nat)}
    (hLy : L.Perm (ys ++ L')) {σ : RtState} {σr : List (BitVec 64 × Nat)} {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F)
    (hk : Kept m0.dmem d.dmem) (hdf : d.df = false) (hp : (L ++ Fr).Perm xs) (hrt : RtF rt σ0 m0 Fr σ d)
    (h1 : σ.live.Perm (L ++ σr)) {cr : List (BitVec 64 × Nat)}
    (hcr : ∀ r ∈ cr, 0 < r.2 ∧ (Inside rs r.1 r.2 ∨ Inside L' r.1 r.2))
    (hcp : cr.Pairwise fun a b => Apart a.1 a.2 b.1 b.2) :
    DropIn rt Sr σ cr ys d := by
  have hC := ctx h (F := F) (by omega)
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨hrsA, hxsA, hpw⟩ := in_apart h
  have hLx : ∀ {y}, y ∈ L → y ∈ xs := fun hy => hp.mem_iff.mp (List.mem_append_left _ hy)
  have hyL : ∀ {y}, y ∈ ys → y ∈ L := fun hy => hLy.mem_iff.mpr (List.mem_append_left _ hy)
  have hL'L : ∀ {y}, y ∈ L' → y ∈ L := fun hy => hLy.mem_iff.mpr (List.mem_append_right _ hy)
  have hlive : ∀ {y}, y ∈ L → y ∈ σ.live := fun hy => h1.mem_iff.mpr (List.mem_append_left _ hy)
  have hnwrs : ∀ o ∈ rs, NoWrap o.1 o.2 := fun o ho => (hrsA o ho).1
  have hnwL : ∀ o ∈ L', NoWrap o.1 o.2 := fun o ho => (hxsA o (hLx (hL'L ho))).1
  have hnd : (ys ++ L').Nodup := hLy.nodup_iff.mp ((hp.nodup_iff.mpr (xs_nodup h)).sublist (List.sublist_append_left _ _))
  -- the callee's stack is inside the caller's
  have hstk : ∀ {b : BitVec 64} {n : Nat}, Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8) →
      Apart b n (rspOf d - BitVec.ofNat 64 Sr) (Sr + 8) := fun hap => by
    have h64 := rsp_sub (x := rspOf m0) (n := F) (by omega)
    unfold Apart at hap ⊢
    rw [hd, rsp_sub (by rw [h64]; omega), h64]
    rw [rsp_sub hS0] at hap
    omega
  have hcrA : ∀ r ∈ cr, NoWrap r.1 r.2 ∧ Apart r.1 r.2 (rspOf d - BitVec.ofNat 64 Sr) (Sr + 8) ∧
      ∀ y ∈ ys, Apart r.1 r.2 y.1 y.2 := fun r hr => by
    obtain ⟨hn, hin | hin⟩ := hcr r hr
    · exact ⟨hin.noWrap hnwrs hn, hstk (hin.apart hnwrs hn fun o ho => (hrsA o ho).2.1),
        fun y hy => hin.apart hnwrs hn fun o ho => (hrsA o ho).2.2 y (hLx (hyL hy))⟩
    · refine ⟨hin.noWrap hnwL hn, hstk (hin.apart hnwL hn fun o ho => (hxsA o (hLx (hL'L ho))).2),
        fun y hy => hin.apart hnwL hn fun o ho => ?_⟩
      have hne : o ≠ y := fun he => by
        subst he
        exact (List.nodup_append.mp hnd).2.2 o hy o ho rfl
      exact apart_of_mem hpw (hLx (hL'L ho)) (hLx (hyL hy)) hne
  refine ⟨callee_pre h hSr hd hk hp hrt, hdf, fun r hr i hi => ?_, fun y hy => ⟨hlive (hyL hy),
    fun i hi => hk _ ((blk_facts h (hLx (hyL hy))).2.1 i hi), (blk_facts h (hLx (hyL hy))).2.2.1⟩,
    fun a ⟨r, hr, hin⟩ => ?_, ⟨fun r hr => ?_, ?_⟩⟩
  · rcases (hcr r hr).2 with hin | hin
    · exact hk _ (inside_mine h hin hi).1
    · obtain ⟨o, ho, j, hj, he⟩ := hin.byte hi
      rw [he]
      exact hk _ ((blk_facts h (hLx (hL'L ho))).2.1 j hj)
  · -- the callee's ranges are not the runtime's
    obtain ⟨hnw, -, -⟩ := hcrA r hr
    have hin' := (inRange_iff hnw).mp hin
    obtain ⟨i, hi, rfl⟩ := addr_of_range hin'.1 hin'.2
    rcases (hcr r hr).2 with hin2 | hin2
    · exact rtF_not_mine hp hrt (inside_mine h hin2 hi)
    · obtain ⟨o, ho, j, hj, he⟩ := hin2.byte hi
      rw [he]
      exact hrt.1.2.1.1 o (hlive (hL'L ho)) j hj
  · simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact (hcrA r hr).1
    · show NoWrap (rspOf d - BitVec.ofNat 64 Sr) (Sr + 8)
      have h64 := rsp_sub (x := rspOf m0) (n := F) (by omega)
      unfold NoWrap
      rw [hd, rsp_sub (by rw [h64]; omega), h64]
      omega
    · exact (hxsA r (hLx (hyL hr))).1
  · rw [List.pairwise_append]
    refine ⟨hcp, List.pairwise_cons.mpr ⟨fun y hy => apart_symm (hstk (hxsA y (hLx (hyL hy))).2),
      (List.nodup_append.mp hnd).1.pairwise_of_forall_ne fun a ha b hb hne =>
        apart_of_mem hpw (hLx (hyL ha)) (hLx (hyL hb)) hne⟩, fun a ha b hb => ?_⟩
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact (hcrA a ha).2.1
      · exact (hcrA a ha).2.2 b hb

end


/-! ## After a callee -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F : Nat} {σ0 : RtState} {rs xs : List (BitVec 64 × Nat)}
  {m0 : MachineData}

/-- **After a callee that takes back the live blocks `ys`**: the memory with `ys` freed. -/
theorem mem_drop (h : DropIn rt S σ0 rs xs m0) (hSr : Sr + F ≤ S) {L L' ys Fr : List (BitVec 64 × Nat)}
    (hLy : L.Perm (ys ++ L')) {d d' : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F)
    (hk : Kept m0.dmem d.dmem) (hkeep : Keep m0 L d) (hhole0 : HoleKept m0 d) {σ σ' : RtState}
    {σr : List (BitVec 64 × Nat)} (hp : (L ++ Fr).Perm xs) (hrt : RtF rt σ0 m0 Fr σ d)
    (h0 : σ0.live.Perm (xs ++ σr)) (h1 : σ.live.Perm (L ++ σr))
    (hpost : RtPost rt Sr σ σ' (InRegions ys) d d') (hlive : σ.live.Perm (ys ++ σ'.live))
    (hdf : d'.df = false) (hhole : HoleKept d d') : Mem rt σ0 m0 xs L' d' := by
  have hC := ctx h (F := F) (by omega)
  have hp' : (L' ++ (ys ++ Fr)).Perm xs := by
    refine List.Perm.trans ?_ hp
    rw [← List.append_assoc]
    exact ((List.perm_append_comm.trans hLy.symm).append_right Fr)
  have hnd' := hp'.nodup_iff.mpr (xs_nodup h)
  have hLx : ∀ {y}, y ∈ L → y ∈ xs := fun hy => hp.mem_iff.mp (List.mem_append_left _ hy)
  have hL'L : ∀ {y}, y ∈ L' → y ∈ L := fun hy => hLy.mem_iff.mpr (List.mem_append_right _ hy)
  have hyL : ∀ {y}, y ∈ ys → y ∈ L := fun hy => hLy.mem_iff.mpr (List.mem_append_left _ hy)
  refine ⟨ys ++ Fr, hdf, hp', ⟨σ', σr, ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a ha => ?_⟩, h0, ?_⟩,
    fun b hb i hi => ?_, hhole0.trans hhole⟩
  · rcases hpost.2.2.2.2.1 a ha with h' | h' | ⟨y, hy, hin⟩
    · rcases hrt.2 a h' with h' | h' | ⟨f, hf, hin⟩
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr ⟨f, List.mem_append_right _ hf, hin⟩)
    · exact .inr (.inl (unm_of_kept hk h'))
    · exact .inr (.inr ⟨y, List.mem_append_left _ hy, hin⟩)
  · refine (List.perm_append_left_iff ys).mp (hlive.symm.trans (h1.trans ?_))
    rw [← List.append_assoc]
    exact hLy.append_right σr
  · have hbL := hL'L hb
    have hbx := hLx hbL
    have hbσ : b ∈ σ.live := h1.mem_iff.mpr (List.mem_append_left _ hbL)
    rw [← hkeep b hbL i hi]
    obtain ⟨-, hmapb, -⟩ := blk_facts h hbx
    refine hpost.2.2.2.1 _ fun h' => ?_
    rcases h' with h' | h' | ⟨y, hy, hin⟩ | h'
    · exact hrt.1.2.1.1 b hbσ i hi h'
    · exact (hC.xs _ (blk_byte hbx hi)).2.2 (callee_out hC hSr hd h').2.2
    · have hne : y ≠ b := fun he => by
        subst he
        exact (List.nodup_append.mp hnd').2.2 y hb y (List.mem_append_left _ hy) rfl
      exact blk_not_in h (hLx (hyL hy)) hbx hne hi hin
    · have := hk _ (hmapb i hi)
      rw [Option.isNone_iff_eq_none.mp h'] at this; cases this

end


/-! ## `free` -/

section
variable [Kraken.Labels] {rt : Runtime} {Sr : Nat}

/-- `RtPost` with a larger write set. -/
theorem rtPost_mono {Sr : Nat} {σ σ' : RtState} {G G' : BitVec 64 → Prop} {d1 d2 : MachineData}
    (h : RtPost rt Sr σ σ' G d1 d2) (hG : ∀ a, G a → G' a) : RtPost rt Sr σ σ' G' d1 d2 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono fun a h' => h'.imp_right (Or.imp_right (Or.imp_left (hG a))),
    fun a h' => (h.2.2.2.2.1 a h').imp_right (Or.imp_right (hG a)), h.2.2.2.2.2⟩

/-- **`free`'s contract as a drop's**: `free` of the live block `x`, its address in RDI. -/
theorem free_call {σ : RtState} {x : BitVec 64 × Nat} {d : MachineData}
    (hin : DropIn rt Sr σ [] [x] d) (hrdi : reg d .rdi = x.1) :
    (FreePre rt Sr σ x.2 d ∧ d.df = false) ∧ ∀ d2, (FreePost rt Sr σ x.2 d d2 ∧ d2.df = false) →
      DropOut rt Sr σ [x] d d2 := by
  obtain ⟨hrt, hdf, -, hbl, -⟩ := hin
  obtain ⟨hlive, hmap, hnw⟩ := hbl x List.mem_cons_self
  have h0 : x.1 ≠ 0 := (hrt.2.2.1.2.2 x hlive).2.2.1
  refine ⟨⟨⟨hrt, .inr ⟨by rw [hrdi]; exact hlive, by rw [hrdi]; exact hmap, by rw [hrdi]; exact hnw⟩⟩, hdf⟩,
    fun d2 ⟨⟨σ', hc, hhole⟩, hdf2⟩ => ?_⟩
  rw [hrdi] at hc
  obtain ⟨-, hrp, hl⟩ := hc.resolve_left fun h' => h0 h'.1
  refine ⟨σ', rtPost_mono hrp fun a ha => ⟨x, List.mem_cons_self, ha⟩, ?_, hdf2, hhole⟩
  rw [hl]
  exact List.perm_cons_erase hlive

end

/-! ## A call -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F : Nat} {σ0 : RtState} {rs xs : List (BitVec 64 × Nat)}
  {m0 : MachineData}

/-- **A call of a callee that takes back the live blocks `ys`**, from a standard cut whose regions
past the frame and the GOT slot are inside the value or inside live blocks other than `ys`
(`RegsIn rs L'`); the leaf writes only the return address. `hcall`: from the callee's `DropIn` at
the call (any ranges `cr`, `callee_in`) and the bytes of the value and the live blocks as at the
entry, the callee's precondition, and its postcondition gives `DropOut`. -/
theorem call_step (h : DropIn rt S σ0 rs xs m0) (hSr : Sr + F ≤ S) (hF : 8 ≤ F)
    {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) A P g st) (hA0 : Std F A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    (hww : writesWithin Sy [(0, 0, 8)] = true) (hrspS : Sy.reg .rsp = some (.ptr 0 0))
    {L L' ys : List (BitVec 64 × Nat)} (hLy : L.Perm (ys ++ L')) (hM : Mem rt σ0 m0 xs L st.data)
    (hreg : RegsIn rs L' A g)
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} (hspec : Spec (Kraken.label! l) Pc Qc)
    (hcall : ∀ σ, (∀ cr : List (BitVec 64 × Nat), (∀ r ∈ cr, 0 < r.2 ∧ (Inside rs r.1 r.2 ∨ Inside L' r.1 r.2)) →
        cr.Pairwise (fun a b => Apart a.1 a.2 b.1 b.2) → DropIn rt Sr σ cr ys st1.data) →
      Agree m0.dmem st1.data.dmem L →
      (∀ a, Mine xs σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a) →
      Pc st1.data ∧ ∀ d2, Qc st1.data d2 → DropOut rt Sr σ ys st1.data d2)
    (hi : B.i = i) {p : Nat} {res : List (Reg64 × Nat)}
    (hres : ∀ q ∈ res, Sy.reg q.1 = some (.var q.2) ∧ calleeSaved q.1 = true)
    (hok : callOk2 [] res [] A B p Sy [(0, 0, 8)] [] [] = true)
    (hcov : (A.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf res []) A B) = true)
    (hal : B.aliases = []) (hbd : B.bounds = [])
    (hfresh : ∀ d2 : MachineData, Kept m0.dmem d2.dmem → Fresh2 m0 d2 (Out F xs σ0 S m0) B g p)
    (hP' : ∀ d2 : MachineData, Mem rt σ0 m0 xs L' d2 → P' g d2) :
    Eventually (step1 Host.exe)
      (fun st2 => At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) B P' g st2) st1 := by
  have hS : F ≤ S := by omega
  have hC := ctx h hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have r0 := region0 hA hA0 (d := st.data)
  have r1 := region1 hA hA0 (d := st.data)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrspS]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq r0]
    exact BitVec.add_zero _
  have hM1 := mem_leaf h hS hA hA0 hm hww (by simp [LimF]; omega) hM
  obtain ⟨Fr, hdf1, hp, ⟨σ, σr, hrt, h0, h1⟩, hkeep1, hhole1⟩ := id hM1
  have hLx : ∀ {y}, y ∈ L → y ∈ xs := fun hy => hp.mem_iff.mp (List.mem_append_left _ hy)
  have hL'L : ∀ {y}, y ∈ L' → y ∈ L := fun hy => hLy.mem_iff.mpr (List.mem_append_right _ hy)
  have hyL : ∀ {y}, y ∈ ys → y ∈ L := fun hy => hLy.mem_iff.mpr (List.mem_append_left _ hy)
  have hnd : (ys ++ L').Nodup := hLy.nodup_iff.mp ((hp.nodup_iff.mpr (xs_nodup h)).sublist
    (List.sublist_append_left _ _))
  have hmine1 : ∀ a, Mine xs σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a :=
    fun a ha => by
      rw [← mine_kept hC hA (std_dirty hA0) ha]
      exact hm.sameOutside_within hA.wf hww a fun h' =>
        ha.2.2.1 (scratch_ret (lim_frame h hS hA hA0 (lim := [(0, 0, 8)])
          (by simp [LimF]; omega) h').2.2.2.2)
  obtain ⟨hPc, hQ⟩ := hcall σ (fun cr hcr hcp => callee_in h hSr hLy hrsp hk0 hdf1 hp hrt h1 hcr hcp)
    (fun a ⟨y, hy, hin⟩ => by
      have hnw := (blk_facts h (hLx hy)).2.2.1
      have hin' := (inRange_iff hnw).mp hin
      obtain ⟨j, hj, rfl⟩ := addr_of_range hin'.1 hin'.2
      exact hkeep1 y hy j hj) hmine1
  -- a byte of the cut's regions is not in the callee's footprint
  have hfr : ∀ a, (rspOf m0).toNat - F ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 →
      ¬(σ.own a ∨ scratch st1.data Sr a ∨ InRegions ys a) := fun a h1' h2' h' => by
    obtain ⟨hm', ho, hout⟩ := frame_ok hC h1' h2'
    rcases h' with h' | h' | h'
    · rcases rtF_own hp hrt h' with h' | h' | h'
      · exact ho h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm'; cases hm'
      · exact hout (.inr (.inr h'))
    · obtain ⟨-, hlt, -⟩ := callee_out hC hSr hrsp h'; omega
    · exact hout (.inr (.inr (by obtain ⟨y, hy, hin⟩ := h'; exact ⟨y, hLx (hyL hy), hin⟩)))
  have hσL : ∀ {y}, y ∈ L → y ∈ σ.live := fun hy => h1.mem_iff.mpr (List.mem_append_left _ hy)
  have hfree' : ("free" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  have hreg' : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ j < n, ¬(σ.own (b + BitVec.ofNat 64 j) ∨ scratch st1.data Sr (b + BitVec.ofNat 64 j) ∨
        InRegions ys (b + BitVec.ofNat 64 j)) := fun r b n hr j hj => by
    rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · match r, hr2 with
      | 0, _ =>
        rw [r0, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
        exact hfr _ (frame_in hC hj).1 (frame_in hC hj).2
      | 1, _ =>
        rw [r1, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
        rintro (h' | h' | ⟨y, hy, hin⟩)
        · exact (hrt.1.2.2.1 _ hfree').2.2 j hj h'
        · exact hC.pre.2.2.2.2.2 _ hfree' j hj (callee_out hC hSr hrsp h').2.2
        · exact hrt.1.2.2.2.1 y (hσL (hyL hy)) _ hfree' j hj hin
    · rcases hreg r b n hr2 hr with hin | hin
      · have hmi := inside_mine h hin hj
        rintro (h' | h' | ⟨y, hy, hin'⟩)
        · exact rtF_not_mine hp hrt hmi h'
        · exact hmi.2.2.1 (callee_out hC hSr hrsp h').2.2
        · exact hmi.2.2.2 ⟨y, hLx (hyL hy), hin'⟩
      · obtain ⟨o, ho, j', hj', he⟩ := hin.byte hj
        rw [he]
        rintro (h' | h' | ⟨y, hy, hin'⟩)
        · exact hrt.1.2.1.1 o (hσL (hL'L ho)) j' hj' h'
        · exact (hC.xs _ (blk_byte (hLx (hL'L ho)) hj')).2.2 (callee_out hC hSr hrsp h').2.2
        · have hne : y ≠ o := fun he' => by
            subst he'
            exact (List.nodup_append.mp hnd).2.2 y hy y ho rfl
          exact blk_not_in h (hLx (hyL hy)) (hLx (hL'L ho)) hne hj' hin'
  refine Eventually.mono (At2.call hA hm hpc hspec hPc hi (σ := []) (res := res) (resM := []) (p := p)
    (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRegions ys a ∨ (st1.data.dmem.get? a).isNone)
    (P' := fun g' d => P' g d ∧ g' = g) hok ?_) fun st2 h' => by
      obtain ⟨hp'', he⟩ := h'.p
      rw [he] at h'
      exact { h' with p := hp'' }
  intro st2 hq
  obtain ⟨σ', hrp, hlive, hdf2, hhole2⟩ := hQ st2.data hq
  have hk2 : Kept m0.dmem st2.data.dmem := hk0.trans hrp.1.2
  have hgC : gC [] res [] (A.envAt k g st.data) st2.data = g := by
    funext j
    unfold gC
    split
    · rename_i q hq'
      obtain ⟨hq1, -⟩ := List.find?_eq_some_iff_append.mp hq'
      have hqm : q ∈ res := List.mem_of_find?_eq_some hq'
      obtain ⟨hr, hcs⟩ := hres q hqm
      simp only [beq_iff_eq] at hq1
      rw [hrp.1.1 q.1 hcs, hm.regs q.1 _ hr, ← hq1]
      rfl
    · rfl
  rw [hgC]
  refine ⟨CallEff.of_rtpost hrp hk0 (fun a h' => ?_) (fun a h' => .inl (callee_out hC hSr hrsp h').1)
      (fun a ⟨y, hy, hin⟩ => .inl (.inr (.inr ⟨y, hLx (hyL hy), hin⟩)))
      (fun r b n hr j hj => hk1 _ (hA.wf.mapped r b n hr j hj)) hreg',
    (fun c hc => by cases hc), hfresh _ hk2, (fun q hq' => by rw [hal] at hq'; cases hq'),
    (fun q hq' => by rw [hbd] at hq'; cases hq'),
    fun a h' => h'.elim (fun h' => .inl (covered_all (ex := exOf res []) (fun _ _ => rfl) hcov h'))
      (fun h' => .inr (.inl h')),
    ⟨hP' _ (mem_drop h hSr hLy hrsp hk0 hkeep1 hhole1 hp hrt h0 h1 hrp hlive hdf2 hhole2), rfl⟩⟩
  rcases rtF_own hp hrt h' with h' | h' | h'
  · exact .inl (.inl h')
  · exact .inr h'
  · exact .inl (.inr (.inr h'))

end

end

end ProverAsm.Bus.X64.LayoutOf.Drops
