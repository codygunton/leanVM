module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.LoopHead
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Call
public import ProverX64V3Clmul.Runtime.Common

/-!
# `quicksort`'s calls of `memcpy`

The partitions copy a part of the scratch back into `v` by `memcpy` through its GOT slot
(`MemcpySpec`, with the stack below the frame). `rtPost_memcpy` reads `memcpy`'s return as the
runtime's (`RtPost`), the destination given; `memcpy_at` takes a call leaf that copies the scratch's
first `w` words to `v`'s word `o` to the cut after the call, where those words of `v` are the
scratch's and every other byte of `v` and the scratch is as before.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- **`memcpy`'s return as the runtime's**: it wrote the destination and its stack, neither the
runtime's nor a GOT slot. -/
theorem rtPost_memcpy [Kraken.Labels] {rt : Runtime} {S' : Nat} {σ : RtState} {m m' : MachineData}
    (hrt : RtPre rt S' σ m)
    (hd : ∀ p, InRange (reg m .rdi) (reg m .rdx).toNat p → ¬σ.own p)
    (hg : GotApart (reg m .rdi) (reg m .rdx).toNat)
    (h : UpToScratch S' MemcpyPost m m') :
    RtPost rt S' σ σ (InRange (reg m .rdi) (reg m .rdx).toNat) m m' := by
  obtain ⟨⟨d, ⟨-, -, hso1, hsv⟩, hso2⟩, hk⟩ := h
  have hso : SameOutside m.dmem m'.dmem
      fun p => InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S' p := hso1.trans hso2
  have hsr : ∀ p, scratch m S' p → scratchRet m S' p := fun p h => by
    unfold scratch InRange at h; unfold scratchRet InRange; omega
  refine ⟨⟨hsv.1, hk⟩, rt.inv_frame σ _ _ hrt.2.1 fun p hp => hso p fun h => ?_,
    LibcWitness.LiveApart.kept hrt.2.2.1 hk,
    hso.mono (fun p h => h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)),
    (fun p hp => .inl hp), LibcWitness.GotSlots.frame hrt.2.2.2.2.1 fun l hl i hi => hso _ fun h =>
      h.elim (hg l hl i hi) fun h => hrt.2.2.2.2.2 l hl i hi (hsr _ h)⟩
  rcases h with h | h
  · exact hd p h hp
  · exact hrt.2.2.2.1 p (hsr p h) hp

/-- **The words copied**: the bytes of `ys` at `s` copied to `t`. -/
theorem usizes_copy {d d' : DataMem} {s t : BitVec 64} {ys : List Nat} (h : UsizesAt d s ys)
    (hb : BytesAt d' t (NativeRustcX64.bytesOf d s (8 * ys.length))) (hnw : NoWrap t (8 * ys.length)) :
    UsizesAt d' t ys := by
  refine ⟨hnw, fun i hi => ⟨(h.2 i hi).1, fun j hj => ?_⟩⟩
  have hj8 : j < 8 := by
    simpa only [ProverAsm.Bus.X64.toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map,
      List.length_range] using hj
  have hs := (h.2 i hi).2 j hj
  have hb' := hb (8 * i + j) (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
  rw [off, addr_add] at hs ⊢
  rw [hb']
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hs, Option.getD_some]

/-- **Words replaced in the middle**: `M'` written over `M`, the bytes before and after kept. -/
theorem UsizesAt.splice {d d' : DataMem} {b : BitVec 64} {P M M' R : List Nat}
    (h : UsizesAt d b (P ++ M ++ R)) (hn : UsizesAt d' (b + BitVec.ofNat 64 (8 * P.length)) M')
    (hl : M'.length = M.length)
    (he : ∀ t < 8 * (P ++ M ++ R).length, (t < 8 * P.length ∨ 8 * (P.length + M.length) ≤ t) →
      d'.get? (b + BitVec.ofNat 64 t) = d.get? (b + BitVec.ofNat 64 t)) :
    UsizesAt d' b (P ++ M' ++ R) := by
  obtain ⟨hPM, hR⟩ := UsizesAt.split h
  obtain ⟨hP, -⟩ := UsizesAt.split hPM
  have hnw := h.1
  unfold NoWrap at hnw
  simp only [List.length_append] at hnw he
  have hlen : (P ++ M').length = (P ++ M).length := by simp [hl]
  refine UsizesAt.append (UsizesAt.append (StackOffsets.UsizesAt.of_eq hP fun t ht =>
      he t (by omega) (.inl ht)) hn (by unfold NoWrap; simp only [List.length_append]; omega)) ?_
    (by unfold NoWrap; simp only [List.length_append]; omega)
  rw [hlen]
  refine StackOffsets.UsizesAt.of_eq hR fun t ht => ?_
  rw [addr_add]
  simp only [List.length_append] at ht ⊢
  exact he _ (by omega) (.inr (by omega))

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- A range of `v`'s words is `v`'s. -/
theorem vs_of_v (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {o w : Nat} (h : o + w ≤ xs.length)
    {a : BitVec 64} (ha : InRange (reg m0 .rdi + BitVec.ofNat 64 (8 * o)) (8 * w) a) : VS m0 a := by
  have hend := v_end hpre
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
  exact .inl (by rw [inRange_iff (by omega), hn]; omega)

/-- **A call of `memcpy`** from a cut, copying the scratch's first `w` words `ys` to
`v`'s word `o`, to the cut after the call. The call may write all of the cut's born regions (`clim`,
in `v` and the scratch). After it, `v`'s words `o` to `o + w` are `ys`, and every other byte of `v`
and the scratch is as at the call. -/
theorem memcpy_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    (hcpy : MemcpySpec (S - 128)) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st)
    (hcA : FrameCut A) (hcB : FrameCut B) (hdB : (0, 0, 128) ∈ B.dirty) (hbd : B.bounds = [])
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i)
    {σ' : List (Nat × Sym)} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ' [] [] A B p Sy (writable A) clim [] = true)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A.envAt k g st.data) clim a → VS m0 a)
    {o w : Nat} {ys : List Nat} (hw : ys.length = w) (ho : o + w ≤ xs.length)
    (ho' : w ≤ (reg m0 .rcx).toNat)
    (hrdi : reg st1.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * o))
    (hrsi : reg st1.data .rsi = reg m0 .rdx)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 (8 * w))
    (hys : UsizesAt st1.data.dmem (reg m0 .rdx) ys)
    (hreg : RegsOk σ S m0 B (gOf σ' (A.envAt k g st.data)))
    (hba : BornApart B (gOf σ' (A.envAt k g st.data)))
    (hal : ∀ d2 : MachineData, Keeps σ S m0 d2.dmem → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) d2) =
        (B.envAt k (gOf σ' (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ' : ∀ d2 : MachineData, UsizesAt d2.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * o)) ys →
      (∀ a, VS m0 a → ¬InRange (reg m0 .rdi + BitVec.ofNat 64 (8 * o)) (8 * w) a →
        d2.dmem.get? a = st1.data.dmem.get? a) →
      Keeps σ S m0 d2.dmem → Q' (gOf σ' (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') g' st2) ∨ AtStop st2) st1 := by
  subst hw
  obtain ⟨hdf, hinv, hregA, -, -⟩ := hA.p
  have hww := (ww_of_callOk2 hok).1
  have hS' : S - 128 + 128 ≤ S := by omega
  have hrsp1 := rsp_at hA hcA hm hrsp
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt := callee_rtPre hpre hS' hrsp1 hk01 (keeps_leaf hpre hS hA hcA hregA.bornVS hm hww) (inv_leaf hpre hS hA hcA hregA.bornVS hm hww hinv)
  have hdf1 := (Coarsen.df_leaf hm).trans hdf
  have hend := v_end hpre
  have hnws := (s_region hpre).1.1
  unfold NoWrap at hnws
  have h8w : 8 * ys.length < 2 ^ 64 := by omega
  have hn : (reg st1.data .rdx).toNat = 8 * ys.length := by
    rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8w]
  have hdV : ∀ a, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a → VS m0 a := fun a ha => by
    rw [hrdi, hn] at ha; exact vs_of_v hpre ho ha
  obtain ⟨hdo, -, -, hdm⟩ := (InVS.ok hpre (x := (reg m0 .rdi + BitVec.ofNat 64 (8 * o), 8 * ys.length))
    (.inl ⟨by simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega,
      by simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
  obtain ⟨-, -, -, hsm⟩ := (InVS.ok hpre (x := (reg m0 .rdx, 8 * ys.length))
    (.inr ⟨le_rfl, by simp only; omega⟩))
  have hpc' : MemcpyPre st1.data ∧ StackOk st1.data (S - 128) ∧ st1.data.df = false := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hrt.1 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩,
      hrt.1, hdf1⟩
    · rw [hrdi, hn]; exact fun i hi => hk01 _ (hdm i hi)
    · rw [hrsi, hn]; exact fun i hi => hk01 _ (hsm i hi)
    · rw [hrdi, hn]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hrsi, hn]; unfold NoWrap; omega
    · rw [hrdi, hrsi, hn]
      by_cases h0 : ys.length = 0
      · unfold Apart; omega
      · have := vs_apart hpre (j' := 0) (m' := ys.length) ho (by omega) (by omega) (by omega)
        rwa [Nat.mul_zero, BitVec.add_zero] at this
    · rw [hrdi, hn]
      have := hdo.1.2
      simp only at this
      unfold Apart at this ⊢
      rw [toNat_add_ofNat _ _ (by omega)] at this ⊢
      rw [hrsp1, ProverAsm.Commit.X64.toNat_sub_ofNat (by have := (stack_facts hpre).1; omega)]
      rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by have := (stack_facts hpre).1; omega)] at this
      omega
  refine call_at hpre hS hS' hA hcA hcB hdB hbd hm hrsp1 hpc
    (Pc := fun m ↦ MemcpyPre m ∧ StackOk m (S - 128) ∧ m.df = false)
    (Qc := fun m m' ↦ UpToScratch (S - 128) MemcpyPost m m' ∧ m'.df = false)
    (fun m h => (hcpy m h).mono fun _ h => .inl h) hpc' hi hok
    (G := InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat) hdV
    (fun r b n hr hb i hi _ => hcl r b n hr hb i hi) hclv
    (fun d2 h => ⟨rtPost_memcpy hrt (fun p hp => (VS.ok hpre (hdV p hp)).1)
      (fun l hl i hi h' => (got_mine hpre hl hi).2.2.2 (hdV _ h')) h.1, h.2⟩) hreg hba hal
    fun d2 hq hkeep2 _ => ?_
  obtain ⟨⟨d, ⟨-, hby, hso1, -⟩, hso2⟩, -⟩ := hq.1
  have hscr : ∀ a, VS m0 a → ¬scratch st1.data (S - 128) a := fun a ha h =>
    (VS.ok hpre ha).2.1 (callee_scratch hpre hS' hrsp1 h).2.2
  have hd2 : ∀ a, VS m0 a → d2.dmem.get? a = d.get? a := fun a ha => hso2 a (hscr a ha)
  refine hQ' d2 ?_ (fun a ha hout => (hd2 a ha).trans (hso1 a ?_)) hkeep2
  · rw [hrdi, hrsi, hn] at hby
    refine usizes_copy (d := st1.data.dmem) hys (fun j hj => ?_)
      (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
    have hj' : j < 8 * ys.length := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj; omega
    rw [hd2 _ (vs_of_v hpre ho (by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj'))]
    exact hby j (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
  · rw [hrdi, hn]; exact hout
end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
