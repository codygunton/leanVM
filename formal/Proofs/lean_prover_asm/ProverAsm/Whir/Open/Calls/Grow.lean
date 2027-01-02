module

public import ProverAsm.Whir.Open.Calls.Swap
public import ProverAsm.Contract.Whir.OpenTerms
public import ProverAsm.Whir.Rec.Kit.Run
public import ProverAsm.Whir.Rec.Kit.Objects
public import ProverX64V3Clmul.Runtime.GrowOneAbort
import ProverAsm.Transcript.X64Tier.Grown
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A `Vec` that grows by one

- `hdr`, `hdr_block`: the header of a `Vec` as the contracts have it, and its block.
- `grow_step`: a call of a copy of `grow_one` with a full `Vec`. It returns with the elements in a new block, twice as large, or the process ends at a refused allocation.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.RawVec
open ProverAsm.Statement.TranscriptTier (LiveSwap Moved VecHdr Disjoint stackRegion)
open ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits AllocAbort)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The header of a `Vec` of capacity `c` with its buffer at `p`. -/
def hdr (c : Nat) (p : BitVec 64) : VecHdr := ⟨BitVec.ofNat 64 c, p⟩

end

public section

theorem hdr_block {d : DataMem} {v p : BitVec 64} {c : Nat} (hc : UsizeAt d v c) (hp : UsizeAt d (off v 8) p.toNat) (size : Nat) : (hdr c p).block size = vecBlock d v size := by
  unfold VecHdr.block vecBlock hdr
  rw [usize_word hc, usize_word hp, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.1]
  by_cases h : c = 0
  · rw [h]; rfl
  · rw [ite_eq_right h, ite_eq_right fun e ↦ h ?_]
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.1] at this

/-- **The live blocks after a growth**, for elements of any size. -/
theorem liveSwap_grown {σ σ' : RtState} {h h' : VecHdr} {size : Nat} (hs : 0 < size) (hpw : LiveDisjoint σ) (heq : σ'.live = h'.block size ++ (h.block size).foldl List.erase σ.live) :
    LiveSwap σ σ' (h.block size) (h'.block size) := by
  intro b
  rw [heq, List.mem_append]
  by_cases hc : h.cap = 0
  · have e : h.block size = [] := by unfold VecHdr.block; exact ite_eq_left hc
    rw [e]
    simp [or_comm]
  · have e : h.block size = [(h.ptr, size * h.cap.toNat)] := by unfold VecHdr.block; exact ite_eq_right hc
    have hpos : 0 < (h.ptr, size * h.cap.toNat).2 := Nat.mul_pos hs (Nat.pos_of_ne_zero fun h0 ↦ hc (BitVec.eq_of_toNat_eq (by simpa using h0)))
    rw [e, List.foldl_cons, List.foldl_nil, ProverAsm.Transcript.X64Tier.mem_erase_iff_of_apart hpw hpos, List.mem_singleton]
    exact or_comm

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- **`grow_one`** of a full `Vec` at `v`, called from the body. -/
theorem grow_step {sym : Label} {size len : Nat} {v p : BitVec 64} {L : List (Nat × Nat)} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
    (hg : GrowOneAbortFor sym size 8 rt Sr) (hs : 0 < size) (hs' : size ≤ 2 ^ 10) (hSr : Sr + (F + 8) ≤ S) (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0)
    (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! sym) (hdi : reg st.data .rdi = v)
    (hcap : UsizeAt st.data.dmem v len) (hptr : UsizeAt st.data.dmem (off v 8) p.toNat) (hlen : len ≤ 2 ^ 51) (hold : ∀ b ∈ vecBlock st.data.dmem v size, b ∈ own)
    (hv : Spot S Sr ps own (vecBlock st.data.dmem v size) m0 st.data F n L v 16) (hr : Reaches s0 st)
    (cont : ∀ st' σ'' p', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → SwapStay ps m0 F n L (InRange v 16) own (vecBlock st.data.dmem v size) st.data st'.data → Reaches s0 st' →
      CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' (swapped own (vecBlock st.data.dmem v size) [(p', size * max (2 * len) 4)]) st'.data →
      ((p', size * max (2 * len) 4) ∉ own ∨ (p', size * max (2 * len) 4) ∈ vecBlock st.data.dmem v size) →
      UsizeAt st'.data.dmem v (max (2 * len) 4) → UsizeAt st'.data.dmem (off v 8) p'.toNat → p'.toNat % 8 = 0 → BytesAt st'.data.dmem p' (bytesOf st.data.dmem p (size * len)) →
      Eventually (step1 Host.exe) R st')
    (stop : ∀ st', Reaches st st' → AllocAbort st' → R st') : Eventually (step1 Host.exe) R st := by
  have hb := hdr_block hcap hptr size
  have hc64 : (hdr len p).cap.toNat = len := by unfold hdr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap.1]
  have hL : Lent S Sr ps own m0 st.data ((v, 16) :: vecBlock st.data.dmem v size) := fun r hr ↦ (List.mem_cons.mp hr).elim (fun e ↦ hv.lent r (e ▸ List.mem_singleton_self _)) fun hr ↦ by
    have := block_lent H h hF hSr (hold r hr) (o := 0) (k := r.2) (by omega) r (by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact List.mem_singleton_self _)
    exact this
  have hone : (vecBlock st.data.dmem v size).length ≤ 1 := by unfold vecBlock; split <;> simp
  have hpw : ((v, 16) :: vecBlock st.data.dmem v size).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ?_⟩
    · obtain ⟨-, hw, -, -, hpos, -⟩ := own_live h (hold b hb)
      exact Fragment.apart_of_disjoint (Nat.zero_lt_succ _) hpos (hv.lent _ (List.mem_singleton_self _)).1 hw fun q hq ↦ hv.old b hb q hq
    · match vecBlock st.data.dmem v size, hone with
      | [], _ => exact .nil
      | [_], _ => exact List.pairwise_singleton _ _
  have hreg := hL.regions H h (by omega) (by omega) hSr (fun r hr h0 ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd h0 (by simp)
    · exact absurd h0 (by have := (own_live h (hold r hr)).2.2.2.2.1; omega)) hpw
  obtain ⟨hrg, hpw'⟩ := hreg
  have hrv := hrg _ List.mem_cons_self
  have hstk : NoWrap (rspOf st.data - BitVec.ofNat 64 Sr) (Sr + 8) := by
    have h1 := H.rsp
    have h2 : (rspOf st.data).toNat = (rspOf m0).toNat - (F + 8) := by rw [h.rsp, H.sub (by omega)]
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
    omega
  have hp512 : size * max (2 * len) 4 + 8 ≤ 2 ^ 63 := by
    have h1 : max (2 * len) 4 ≤ 2 ^ 52 := by omega
    have := Nat.mul_le_mul hs' h1
    omega
  have hP : GrowOnePreFor size rt Sr σ' (hdr len p) st.data ∧ GrowFits size (hdr len p) := by
    refine ⟨⟨h.rule H h16 (by omega), h.rtPre H (by omega) hSr, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hdi, hc64]; exact wordAt_of_usizeAt hcap
    · rw [hdi]; exact wordAt_of_usizeAt hptr
    · rw [hc64]
      have := Nat.mul_le_mul_left size (show len ≤ max (2 * len) 4 by omega)
      omega
    · rw [hb]
      exact fun b hb ↦ ⟨h.own.live b (hold b hb), (own_live h (hold b hb)).1, (own_live h (hold b hb)).2.1⟩
    · rw [hb, hdi]
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, (List.pairwise_cons.mp hpw').2⟩⟩⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hrv.1.1
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hstk
          · exact (hrg r (List.mem_cons_of_mem _ hr)).1.1
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hrv.1.2
        · exact (List.pairwise_cons.mp hpw').1 r hr
      · exact (hrg r (List.mem_cons_of_mem _ hr)).1.2.symm
    · rw [hdi]
      rintro q ⟨r, hr, hq⟩
      rw [List.mem_singleton.mp hr] at hq
      exact (hv.lent.now H h (by omega) ⟨_, List.mem_singleton_self _, hq⟩).1
    · rw [hdi]; exact hrv.2.2
    · unfold GrowFits; rw [hc64]; exact hp512
  refine call_step (hg σ' (hdr len p)) hpc hP hr (fun st' hpc' hsp hQ hr' ↦ ?_) stop
  obtain ⟨σ'', h', hR, ⟨hw0, hw8⟩, hcp, -, hal, -, hby, hlv, hmv, hno, -, -, hdf⟩ := hQ
  rw [hdi, hb] at hR
  rw [hdi] at hw0 hw8 hno
  rw [hb] at hmv
  have hsw := liveSwap_grown hs h.la.2.1 hlv
  rw [hb] at hsw
  rw [hc64] at hcp hby
  have hb' : h'.block size = [(h'.ptr, size * max (2 * len) 4)] := by
    unfold VecHdr.block
    rw [hcp, ite_eq_right fun e ↦ ?_]
    rw [e] at hcp
    have : (0#64).toNat = 0 := rfl
    have : max (2 * len) 4 = 0 := hcp.symm
    omega
  rw [hb'] at hsw hmv
  have hpos : ∀ b ∈ [(h'.ptr, size * max (2 * len) 4)], 0 < b.2 := fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact Nat.mul_pos hs (by omega)
  refine cont st' σ'' h'.ptr hpc' hsp (swap_stay H hAr h hF hSr hold hR hv) hr' (swap_kept H h hF hSr hR hold hsp hdf hsw hmv (Nat.le_refl _) hpos (fun q hq ↦ ((hv.lent _ (List.mem_singleton_self _)).2 q hq).1)
    fun q hq ↦ hno q ⟨_, List.mem_singleton_self _, hq⟩) (swap_new h hold hmv hpos (List.mem_singleton_self _)) ?_ ?_ hal hby
  · rw [hcp] at hw0
    exact usizeAt_of_wordAt hw0 (by omega)
  · exact usizeAt_of_wordAt hw8 h'.ptr.isLt

end

#guard_axioms grow_step

end ProverAsm.Whir.Open
