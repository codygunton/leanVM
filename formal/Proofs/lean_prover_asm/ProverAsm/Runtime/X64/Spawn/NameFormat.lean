module

public import ProverAsm.Runtime.X64.Spawn.Kit
public import ProverAsm.Runtime.X64.FormatConfined
public import ProverAsm.Heavy

/-!
# A worker's name: `format!("parallel-{}", i)`

The one contract of `format!` (`FormatInnerSpec`) at the spawn loop's template and its one argument, a `usize`. The
spawn loop needs a `String` with a block; `Thread::new` tests its bytes itself.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Runtime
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
    VecAt m'.dmem (reg m .rdi) p c n

/-- **`format_inner(out, template, args)`** (RDI, RSI, RDX) for `parallel-{i}`, the argument at `a`: a new `String`, of
capacity `c` above `0`. -/
def NameFormatSpecR [Host] (tr : Steps) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ i a, SpecOrStopR tr (Kraken.label! fmtInnerLabel) (NameFormatPre rt S σ i a) (NameFormatPost rt S σ)

/-- `NameFormatSpecR` at one machine step. -/
def NameFormatSpec [Host] (rt : Runtime) (S : Nat) : Prop := NameFormatSpecR (step1 Host.exe) rt S

end

public section

/-- **The name's contract**, from `format!`'s, under any step relation. -/
theorem name_format_specR [Host] {tr : Steps} {rt : Runtime} {S S0 : Nat} (h : FormatInnerSpecR tr rt S0)
    (hle : S0 ≤ S) : NameFormatSpecR tr rt S := by
  rintro σ i a m ⟨⟨⟨h1, h2, -⟩, -, -⟩, ⟨h3, h4⟩, h5, h6, ⟨h7, h8, h9⟩, h10, h11⟩
  have hst := h1.1
  have hsn : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [toNat_sub_of_le hst.1]
    have hle' := hst.1
    have hlt' := hst.2.1
    omega
  have ea : BitVec.ofNat 64 a.toNat = a := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpre : FormatInnerPre rt S σ namePieces [.usize a.toNat] [(displayUsize i).toUTF8.toList] m := by
    refine ⟨h1, h2, h5, by decide, rfl, h6,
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
  refine (h.up hle σ _ _ _ m hpre).monoR fun st hs ↦ hs.imp_left fun ⟨h12, h13, h14⟩ ↦ ⟨h12, h13, ?_⟩
  obtain ⟨hd, σ', eb, c, p, hpost, hno, ⟨w1, w2, w3, hc, hc', -, -⟩, heb, hl, hh, hk⟩ := h14
  have hpos : 0 < c := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hc
  obtain ⟨-, rfl⟩ := heb.resolve_left fun h ↦ absurd h.1 (Nat.ne_of_gt hpos)
  have hz : ∀ q, InRange p c q → Zone σ [] m q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off hq
    rcases ((hh _ (List.mem_singleton_self _)).2.2 j hj).1 with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact h.elim
  refine ⟨σ', p, c, _, ⟨rtPost_mono hpost fun _ ↦ .inl, fun q hq ↦ ?_, fun R hR ↦ ⟨[], ?_⟩, fun b hb q hq ↦ ?_, hk, hd,
    fun b hb ↦ ?_⟩, hpos, hc', w1, w2, w3, hc⟩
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

/-- **The name's contract**, from `format!`'s. -/
theorem name_format_spec [Host] {rt : Runtime} {S S0 : Nat} (h : FormatInnerSpec rt S0) (hle : S0 ≤ S) :
    NameFormatSpec rt S := name_format_specR (tr := step1 Host.exe) h hle

#guard_axioms name_format_spec

end

end ProverAsm.Runtime.Spawn
