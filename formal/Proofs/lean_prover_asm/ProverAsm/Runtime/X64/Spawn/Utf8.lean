module

public import ProverAsm.Runtime.X64.Spawn.Kit
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Spec
public import ProverX64V3Clmul.Shim.Start.Statics
public import ProverAsm.Heavy

/-!
# `from_utf8` at the spawn loop

`ProverX64V3Clmul/Shim/Start/Callees/FromUtf8/` proves the function; this is its contract in the spawn loop's form. The
spawn loop tests the low half of the word at `out` for `1`, an error.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Shim.Start
open ProverX64V3Clmul.KeccakGkr (stackOk_mapped)
open ProverX64V3Clmul.Shim (utf8WidthLabel utf8WidthBytes)
open NativeRustcX64.Sym (addr_add)

@[expose] public section

/-- **`core::str::from_utf8(out, p, n)`** (RDI, RSI, RDX) of `n < 2 ^ 63` readable bytes, with the table of widths in
place: the word at `out` is `0` and the bytes follow it, or its low half is `1`, an error. -/
def Utf8Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 24 ∧ (reg m .rdx).toNat < 2 ^ 63 ∧
      Mapped m.dmem (reg m .rsi) (reg m .rdx).toNat ∧ NoWrap (reg m .rsi) (reg m .rdx).toNat ∧
      (∀ i < (reg m .rdx).toNat, ¬ scratchRet m S (reg m .rsi + BitVec.ofNat 64 i)) ∧
      ProverAsm.Statement.TablesAt m S [(utf8WidthLabel, utf8WidthBytes)])
    (fun m m' ↦ Eff rt S σ σ (InRange (reg m .rdi) 24) [] [] m m' ∧
      (WordAt m'.dmem (reg m .rdi) 4 1 ∨ (WordAt m'.dmem (reg m .rdi) 8 0 ∧
        WordAt m'.dmem (reg m .rdi + 8#64) 8 (reg m .rsi).toNat ∧
        WordAt m'.dmem (reg m .rdi + 16#64) 8 (reg m .rdx).toNat)))

end

public section

/-- **`from_utf8` meets the spawn loop's contract**, with 24 bytes of stack. -/
theorem utf8_spec [Host] {rt : Runtime} {S k : Nat} (hp : Placed ProverX64V3Clmul.Isa.ConvertsFromUtf8.code k)
    (hS : 24 ≤ S) : Utf8Spec rt S := by
  rintro σ m ⟨⟨⟨h1, h2, -⟩, -, -⟩, ⟨h3, h4⟩, h5, h6, h7, h8, h9⟩
  have hst := h1.1
  have hsn : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hst.1]
    have hle' := hst.1
    have hlt' := hst.2.1
    omega
  have hlen : (bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat).length = (reg m .rdx).toNat := by simp [bytesOf]
  have hbytes : BytesAt m.dmem (reg m .rsi) (bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) := fun i hi ↦ by
    rw [hlen] at hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h6 i hi)
    simp only [bytesOf, List.getElem_map, List.getElem_range, hx, Option.getD_some]
  refine (ProverX64V3Clmul.Shim.Start.FromUtf8.fromUtf8_tag hp (S := S)
    (bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) m ⟨h2, hst, hS, h3.1, h3.2.1,
      apart_of_off (by decide) (by omega) h3.2.1 hsn fun i hi ↦ (h3.2.2 i hi).2, hbytes, hlen, by rw [hlen]; exact h5,
      by rw [hlen]; exact h7, fun hne ↦ ?_, h9⟩).mono fun st ⟨h10, h11, ⟨h12, h13, h14, h15, _, h16⟩, htag⟩ ↦
        ⟨h10, h11, ?_, ?_⟩
  · rw [hlen]
    have hpos : 0 < (reg m .rdx).toNat := hlen ▸ List.length_pos_iff.mpr hne
    exact apart_of_off hpos (by omega) h7 hsn h8
  · have hW : ∀ p, InRange (reg m .rdi) 24 p ∨ scratch m S p → (m.dmem.get? p).isSome ∧ ¬ σ.own p := fun p hp ↦ by
      rcases hp with hp | hp
      · obtain ⟨i, hi, rfl⟩ := inRange_off hp
        exact ⟨h3.1 i hi, (h3.2.2 i hi).1⟩
      · exact ⟨stackOk_mapped hst (scratch_ret hst hp), h1.2.2.2.1 p (scratch_ret hst hp)⟩
    have hs : SameOutside m.dmem st.data.dmem fun p ↦ InRange (reg m .rdi) 24 p ∨ scratch m S p := h14
    refine ⟨⟨h12, rt.inv_frame σ _ _ h1.2.1 fun p hp ↦ hs p fun h ↦ (hW p h).2 hp, LiveApart.of_kept h1.2.2.1 h12.2,
      fun p hp ↦ hs p fun h ↦ hp (h.elim (fun h ↦ .inr (.inr (.inl (.inl h)))) fun h ↦ .inr (.inl h)),
      fun p hp ↦ .inl hp, GotSlots.of_sameOutside h1.2.2.2.2.1 hs fun l hl i hi h ↦ h.elim (h4 l hl i hi)
        fun h ↦ h1.2.2.2.2.2 l hl i hi (scratch_ret hst h)⟩, fun p hp ↦ .inl hp, fun R hR ↦ ⟨[], hR⟩,
      fun b hb ↦ (nomatch hb), h15, h13⟩
  · have hmap : ∀ o, o + 8 ≤ 24 → Mapped st.data.dmem (reg m .rdi + BitVec.ofNat 64 o) 8 := fun o ho i hi ↦ by
      rw [addr_add]
      exact h12.2 _ (h3.1 (o + i) (by omega))
    have hw : ∀ v, ProverAsm.Model.End.fieldOf st.data.dmem (out m) 0 = v → WordAt st.data.dmem (reg m .rdi) 8 v :=
      fun v hv ↦ by
        have h : WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 0) 8 v := ⟨hmap 0 (by decide), hv⟩
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    rcases htag with h0 | h1
    · obtain ⟨h17, h18⟩ := h16 h0
      rw [hlen] at h18
      exact .inr ⟨hw 0 h0, ⟨hmap 8 (by decide), h17⟩, ⟨hmap 16 (by decide), h18⟩⟩
    · exact .inl (wordAt_of_digits (by decide) fun i hi ↦ (hw 1 h1).byte (by omega))

#guard_axioms utf8_spec

end

end ProverAsm.Runtime.Spawn
