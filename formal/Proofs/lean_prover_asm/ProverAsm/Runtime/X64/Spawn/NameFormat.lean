module

public import ProverAsm.Runtime.X64.Fmt.Placed
public import ProverAsm.Runtime.X64.Spawn.Contract
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.Fmt.Decimal
import ProverAsm.Runtime.X64.Fmt.Spec
import ProverAsm.Runtime.X64.Spawn.Kit
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# A worker's name: `format!("parallel-{}", i)`

`format_inner`'s contract at the spawn loop's template and its one argument, a `usize`. The spawn loop needs a `String`
with a block, short and with no zero byte: so `Thread::new`, which takes it, neither panics nor overflows a capacity.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.Fmt (SpecOr)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)
open ProverAsm.Model.Layout.Verifier (displayUsize)

@[expose] public section

/-- The template's pieces: `parallel-`, the argument. -/
def namePieces : List FmtPiece := [.lit [0x70, 0x61, 0x72, 0x61, 0x6c, 0x6c, 0x65, 0x6c, 0x2d], .arg]

/-- `<usize as Display>::fmt`. -/
def fmtUsizeLabel : Label := "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt"

/-- What `NameFormatSpec` asks of the entry. -/
abbrev NameFormatPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (i : Nat) (a : BitVec 64)
    (m : MachineData) : Prop :=
  CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 24 ∧ (reg m .rdx).toNat % 2 = 0 ∧
    BytesAt m.dmem (reg m .rsi) (fmtTemplate namePieces) ∧
    (WordAt m.dmem (reg m .rdx) 8 a.toNat ∧ WordAt m.dmem (reg m .rdx + 8#64) 8 (addrOf fmtUsizeLabel).toNat ∧
      WordAt m.dmem a 8 i) ∧ FmtConstsAt m.dmem ∧
    ∀ r ∈ (reg m .rsi, 12) :: (reg m .rdx, 16) :: (a, 8) :: fmtConstRegions,
      CallerBytes σ S m r.1 r.2 ∧ Apart (reg m .rdi) 24 r.1 r.2

/-- What `NameFormatSpec` says of the return. -/
abbrev NameFormatPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ' p c n, Eff rt S σ σ' (InRange (reg m .rdi) 24) [] [(p, c)] m m' ∧ 0 < c ∧ c < 2 ^ 63 ∧
    VecAt m'.dmem (reg m .rdi) p c n ∧ n + 1 < 2 ^ 63 ∧ ∀ j < n, m'.dmem.get? (p + BitVec.ofNat 64 j) ≠ some 0

/-- **`format_inner(out, template, args)`** (RDI, RSI, RDX) for `parallel-{i}`, the argument at `a`: a new `String`, of
capacity `c` above `0`, with no zero byte. -/
def NameFormatSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ i a, SpecOr (step1 Host.exe) AllocStop (Kraken.label! fmtInnerLabel) (NameFormatPre rt S σ i a)
    (NameFormatPost rt S σ)

end

public section

private theorem digit_ne : ∀ c < 10, UInt8.ofNat (48 + c) ≠ 0 := by decide

/-- A number below `10 ^ k` has at most `k` digits, none of them a zero byte. -/
private theorem dig_ok : ∀ k v, v < 10 ^ k → (Fmt.Num.dig v).length ≤ k ∧ ∀ b ∈ Fmt.Num.dig v, b ≠ 0
  | 0, v, h => by
    obtain rfl : v = 0 := by simpa using h
    exact ⟨Nat.le_refl _, fun _ h ↦ nomatch h⟩
  | k + 1, v, h => by
    by_cases h0 : v = 0
    · subst h0
      exact ⟨Nat.zero_le _, fun _ h ↦ nomatch h⟩
    · obtain ⟨h1, h2⟩ := dig_ok k (v / 10) (by rw [Nat.pow_succ] at h; omega)
      rw [Fmt.Num.dig_step (by omega)]
      refine ⟨by rw [List.length_append]; exact Nat.succ_le_succ h1, fun b hb ↦ ?_⟩
      rcases List.mem_append.mp hb with hb | hb
      · exact h2 b hb
      · rw [List.mem_singleton] at hb
        exact hb ▸ digit_ne _ (Nat.mod_lt _ (by decide))

/-- The name of a `usize`: at most 29 bytes, none of them zero. -/
private theorem name_ok {i : Nat} (h : i < 2 ^ 64) : (fmtText namePieces [Fmt.Num.text i]).length ≤ 29 ∧
    ∀ b ∈ fmtText namePieces [Fmt.Num.text i], b ≠ 0 := by
  have ht : (Fmt.Num.text i).length ≤ 20 ∧ ∀ b ∈ Fmt.Num.text i, b ≠ 0 := by
    by_cases h0 : i = 0
    · subst h0
      rw [Fmt.Num.text_lt (by decide)]
      exact ⟨by decide, fun b hb ↦ by rw [List.mem_singleton] at hb; exact hb ▸ digit_ne 0 (by decide)⟩
    · rw [← Fmt.Num.dig_pos (by omega)]
      exact dig_ok 20 i (Nat.lt_trans h (by decide))
  simp only [fmtText, namePieces, List.append_nil, List.length_append, List.mem_append]
  refine ⟨Nat.add_le_add (show 9 ≤ 9 from Nat.le_refl _) ht.1, fun b hb ↦ hb.elim (fun hb ↦ ?_) (ht.2 b)⟩
  exact (show ∀ b ∈ ([0x70, 0x61, 0x72, 0x61, 0x6c, 0x6c, 0x65, 0x6c, 0x2d] : List UInt8), b ≠ 0 by decide) b hb

/-- **The name's contract**, from the code of `format!` and the C library's `malloc`, `realloc` and `memcpy`, with `S0` bytes
of stack for them. -/
theorem name_format_spec [Host] {rt : Runtime} {S S0 : Nat} (hp : Fmt.FmtPlaced) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hS : S0 + 400 ≤ S) (hS' : 416 ≤ S) : NameFormatSpec rt S := by
  rintro σ i a m ⟨⟨⟨h1, h2, -⟩, -, -⟩, ⟨h3, h4⟩, h5, h6, ⟨h7, h8, h9⟩, h10, h11⟩
  have hst := h1.1
  have hsn : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [toNat_sub_of_le hst.1]
    have hle' := hst.1
    have hlt' := hst.2.1
    omega
  obtain ⟨hlen, hnz⟩ := name_ok (i := i) (h9.2 ▸ wordOf_lt_pow _ _ _)
  have ea : BitVec.ofNat 64 a.toNat = a := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpre : FormatInnerPre rt S σ namePieces [.usize a.toNat] [(displayUsize i).toUTF8.toList] m := by
    refine ⟨h1, (by call_rule h2), h5, by decide, by decide, rfl, h6,
      ⟨h7, ⟨fmtUsizeLabel, List.mem_singleton_self _, h8⟩, ⟨i, by rw [ea]; exact h9, rfl⟩, trivial⟩, h10,
      ⟨h3.1, h3.2.1, fun p hp ↦ ?_, h4, apart_of_off (by decide) (by omega) h3.2.1 hsn fun j hj ↦ (h3.2.2 j hj).2⟩,
      fun r hr ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := inRange_off hp
      exact (h3.2.2 j hj).1
    · have hr' : r ∈ (reg m .rsi, 12) :: (reg m .rdx, 16) :: (a, 8) :: fmtConstRegions := by
        simp only [FmtArg.reads, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, ea] at hr
        exact hr
      obtain ⟨h12, h13⟩ := h11 r hr'
      exact ⟨h12.1, h12.2.1, fun j hj ↦ ⟨(h12.2.2 j hj).1, (h12.2.2 j hj).2, fun hin ↦
        not_inRange_of_apart h3.2.1 h12.2.1 h13 hin (inRange_at h12.2.1 hj)⟩⟩
  refine (Fmt.formatInner_alloc hp hmal hre hmc hS hS' σ _ _ _ (by decide) (Nat.le_trans hlen (by decide)) m hpre).monoR
    fun st hs ↦ hs.imp_left fun ⟨h12, h13, h14⟩ ↦ ⟨h12, h13, ?_⟩
  obtain ⟨hd, σ', eb, c, p, hpost, hno, ⟨w1, w2, w3, hc, hc', -, hby⟩, heb, hl, hh, hk⟩ := h14
  have hpos : 0 < c := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hc
  obtain ⟨-, rfl⟩ := heb.resolve_left fun h ↦ absurd h.1 (Nat.ne_of_gt hpos)
  have hz : ∀ q, InRange p c q → Zone σ [] m q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off hq
    rcases ((hh _ (List.mem_singleton_self _)).2.2 j hj).1 with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact h.elim
  refine ⟨σ', p, c, _, ⟨rtPost_mono hpost (fun _ ↦ .inl) fun _ h ↦ h.elim, fun q hq ↦ ?_, fun R hR ↦ ⟨[], ?_⟩, fun b hb q hq ↦ ?_, hk, hd,
    fun b hb ↦ ?_⟩, hpos, hc', ⟨w1, w2, w3, hc⟩,
    Nat.lt_of_le_of_lt (Nat.succ_le_succ hlen) (by decide), fun j hj hz ↦ hnz _ (List.getElem_mem hj)
      (Option.some.inj ((hby j hj).symm.trans hz))⟩
  · rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd hq (hno q h)
  · rw [hl]
    exact hR.cons _
  · rw [List.mem_singleton] at hb
    subst hb
    exact hz q hq
  · rw [hl] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr hz
    · exact .inl hb

#guard_axioms name_format_spec

end

end ProverAsm.Runtime.Spawn
