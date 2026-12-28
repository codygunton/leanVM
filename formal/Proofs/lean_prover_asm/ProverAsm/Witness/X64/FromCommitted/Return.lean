module

public import ProverAsm.Witness.X64.FromCommitted.Finish
import ProverAsm.Heavy

/-!
# `from_committed`: the runtime at the return

`AtTail.back`: the tail's return, seen from the entry: a state of `Past`, the blocks of the result live and new, no other new block.
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.KeccakGkr

@[expose] public section

/-- The padding follows the inputs' blocks. -/
def Fn.padded (c : Fn) : Bool := decide (c.w < 2 ^ c.sh.nLog / 512)

end

public section

variable [Kraken.Labels] {c : Fn} {σ1 σ2 σ3 : RtState} {l l2 : Nat → BitVec 64 × Nat} {ext sv : BitVec 64} {s e : MachineData}
  {X : BitVec 64 → Prop}

omit [Kraken.Labels] in
/-- The blocks of a runtime are distinct. -/
theorem live_nodup {σ : RtState} {d : DataMem} (h : LiveApart σ d) : σ.live.Nodup := by
  have hp := h.2.1
  unfold LiveDisjoint at hp
  refine hp.imp_of_mem fun {a b} ha _ hab e ↦ ?_
  have hpos := (h.2.2 a ha).2.2.2.2.1
  subst e
  unfold Apart at hab
  omega

/-- A nonempty block in the memory that the runtime could have at the entry was not live there, but as a worker's line. -/
theorem Fn.Pre.new_of_rtMem (hc : c.Pre) {b : BitVec 64 × Nat} (hpos : 0 < b.2)
    (h : RtMem c.σ c.T c.sc.lines c.m.dmem (b.1 + BitVec.ofNat 64 0)) : b ∉ c.σ.live ∨ ∃ i < c.T, b = lineBlock (c.sc.lines i) := by
  refine Classical.byContradiction fun hn ↦ ?_
  simp only [not_or, Classical.not_not, not_exists, not_and] at hn
  have hla := hc.2.2.1.2.2.1
  have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := Tramp.Run.inRange_add hpos
  rcases h with hx | hx | ⟨j, hj, hx⟩
  · exact hla.1 b hn.1 0 hpos hx
  · exact some_none ((hla.2.2 b hn.1).1 0 hpos) hx
  · have hj' : 0 < (c.sc.lines j).2 := by
      unfold InRange at hx
      have hx : 0 < (lineBlock (c.sc.lines j)).2 := by omega
      unfold lineBlock lineBytes at hx
      exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
    exact live_not_both hla hn.1 ((hc.poolReady.1.2.2.2.1 j hj).2.1 hj') (hn.2 j hj) hin hx

/-- **A block that is live at a later point and new since the entry**: `FreshD`. -/
theorem Past.freshD (P : Past c σ1 l e X) (hc : c.Pre) {b : BitVec 64 × Nat} (hb : b ∈ σ1.live)
    (hr : ∀ q, InRange b.1 b.2 q → RtMem c.σ c.T c.sc.lines c.m.dmem q) :
    FreshD c.S c.σ σ1 c.T c.sc.lines c.m e b.1 b.2 := by
  have hla := P.rt.1.2.1
  have h2 := hla.2.2 b hb
  refine ⟨⟨h2.1, h2.2.1, fun i hi ↦ ?_⟩, hb, hc.new_of_rtMem h2.2.2.2.2.1 (hr _ (Tramp.Run.inRange_add h2.2.2.2.2.1))⟩
  have hq := hr _ (Tramp.Run.inRange_add hi)
  exact ⟨.inr (.inr hq), hla.1 b hb i hi, fun hs ↦ hc.stk_disp hs (rtMem_disp hq)⟩

/-- **The return.** -/
structure Back (c : Fn) (σ3 : RtState) (l2 : Nat → BitVec 64 × Nat) (vp ext pad : BitVec 64) (e : MachineData) : Prop where
  past : Past c σ3 l2 e (fun q ↦ InRange c.it 1 q ∨ InRange (reg c.m .rdi) 88 q)
  new : NewLiveIn c.σ σ3 c.T c.sc.lines l2 (resultBlocks vp ext pad c.w c.padded)
  live : ∀ b ∈ resultBlocks vp ext pad c.w c.padded, b ∈ σ3.live ∧ ∀ q, InRange b.1 b.2 q → RtMem c.σ c.T c.sc.lines c.m.dmem q
  itZero : WordAt e.dmem c.it 1 0
  vals : ∀ q, 0 < c.w → InRange ext (2560000 * c.w) q → e.dmem.get? q = some (c.extByte ext c.m.dmem q)

end

public section

variable [Host] {c : Fn} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {ext sv : BitVec 64} {s e : MachineData}

/-- **The tail's return, seen from the entry.** -/
theorem AtTail.back (h : AtTail c σ2 l2 ext sv s) (hc : c.Pre) (hT : Tail.TailPost (c.tail σ2 ext sv s) e) :
    ∃ vp pad σ3, Back c σ3 l2 vp ext pad e ∧ e.df = false ∧ (∀ r, calleeSaved r = true → e.regs.get64 r = c.m.regs.get64 r) ∧
      vp ≠ 0 ∧ vp.toNat % 8 = 0 ∧
      (∀ q ∈ [(0, 1), (8, vp.toNat), (16, 1), (24, if c.w < 2 ^ c.sh.nLog / 512 then 320000 else 2 ^ 64 - 1), (32, pad.toNat),
        (40, 320000), (48, c.w), (56, 1), (64, c.sh.nLog), (72, c.sh.depth), (80, c.w)],
        WordAt e.dmem (reg c.m .rdi + BitVec.ofNat 64 q.1) 8 q.2) ∧
      (∀ q ∈ [(0, 320000 * c.w), (8, ext.toNat), (16, 320000 * c.w), (24, 0), (32, c.w)],
        WordAt e.dmem (vp + BitVec.ofNat 64 q.1) 8 q.2) ∧
      (c.w < 2 ^ c.sh.nLog / 512 → pad ≠ 0 ∧ pad.toNat % 8 = 0 ∧ Tail.PadDone c.sh.depth pad e.dmem) := by
  obtain ⟨vp, pad, ⟨σ3, t1, t2, t3, t4, t5, t6⟩, hdf, hsv, hso, hit, hv0, hv8, hw1, hw2, hpad⟩ := hT
  have hmr : Mapped c.m.dmem (NativeRustcX64.reg c.m .rdi) 88 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmr, -⟩ := hc
    exact hmr
  have hmi : Mapped c.m.dmem c.it 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hitz, -⟩ := hc
    exact hitz.1
  have hla2 := h.past.rt.1.2.1
  have hnd2 := live_nodup hla2
  -- the tail's new blocks, in the runtime's memory
  let bs := (vp, 40) :: Tail.padBs (c.tail σ2 ext sv s) pad
  have hbs : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → σ2.own q ∨ (s.dmem.get? q).isNone := fun b hb q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
    exact t4 b hb j hj
  have hbr : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → RtMem c.σ c.T c.sc.lines c.m.dmem q := fun b hb q hq ↦
    (hbs b hb q hq).elim h.past.own h.past.unm
  have hbpos : ∀ b ∈ bs, 0 < b.2 := fun b hb ↦ by
    simp only [bs, Tail.padBs, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact (by decide : 0 < 40)
    · split at hb
      · rw [List.mem_singleton.mp hb]; exact (by decide : 0 < 2560000)
      · cases hb
  have hbn : ∀ b ∈ bs, b ∉ σ2.live := fun b hb hm ↦ by
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := Tramp.Run.inRange_add (hbpos b hb)
    rcases hbs b hb _ hin with hx | hx
    · exact hla2.1 b hm 0 (hbpos b hb) hx
    · exact some_none ((hla2.2.2 b hm).1 0 (hbpos b hb)) hx
  have hnd : (bs ++ σ2.live).Nodup := by
    refine List.nodup_append.mpr ⟨?_, hnd2, fun a ha b hb e ↦ hbn a ha (e ▸ hb)⟩
    simp only [bs, Tail.padBs]
    split <;> simp
  have hsl : ∀ {b}, b ∈ c.slotB sv → 0 < c.w ∧ b = (sv, 16 * c.w) := fun {b} hb ↦ by
    unfold Fn.slotB at hb
    split at hb
    · next hw => exact ⟨hw, List.mem_singleton.mp hb⟩
    · cases hb
  have hsb : ∀ {b}, b ∈ c.slotB sv → b ∈ c.blocks ext sv := fun hb ↦ List.mem_append_left _ hb
  -- what is live at the return
  have hlive : ∀ b, b ∈ σ3.live ↔ (b ∈ bs ∨ b ∈ σ2.live) ∧ b ∉ c.slotB sv := fun b ↦ by
    have e1 : σ3.live = if 0 < c.w then (bs ++ σ2.live).erase (sv, 16 * c.w) else bs ++ σ2.live := t2
    rw [e1]
    unfold Fn.slotB
    split
    · rw [hnd.mem_erase_iff, List.mem_append, List.mem_singleton]; exact And.comm
    · simp
  have hown : ∀ q, (c.tail σ2 ext sv s).own q → σ2.own q ∨ InRegions (c.slotB sv) q := fun q hq ↦ hq.imp_right fun hx ↦ by
    have hx : InRange sv (16 * c.w) q := hx
    have hw : 0 < c.w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hx; exact absurd hx (Nat.not_lt_zero _)
    exact ⟨(sv, 16 * c.w), by simp [Fn.slotB, hw], hx⟩
  have hfr : ∀ b ∈ c.slotB sv, ∀ q, InRange b.1 b.2 q → RtMem c.σ c.T c.sc.lines c.m.dmem q := fun b hb q hq ↦
    h.past.new (h.live _ (hsb hb)).1 (.inl (h.live _ (hsb hb)).2.1) hq
  have quiet : QuietStep c.rt c.T c.pool c.wp c.cell { c.sc with lines := l2 } (c.slotB sv) σ2 σ3 s.dmem e.dmem := by
    refine ⟨t1, t6, fun b hb hn ↦ (hlive b).2 ⟨.inr hb, hn⟩, fun b hb hn q hq ↦ hbs b (((hlive b).1 hb).1.resolve_right hn) q hq,
      fun q hq ↦ ?_, fun q hq hm ↦ hsv.kept.off q (fun hx ↦ hq (hown q hx)) hm, fun q hq ↦ ?_, fun b hb ↦ (h.live _ (hsb hb)).1,
      fun b hb q hq hm ↦ ?_, fun i hi hx ↦ ?_, fun i h0 hi hx ↦ ?_⟩
    · rcases t3 q hq with hx | hx
      · exact (hown q hx).imp_right .inr
      · exact .inr (.inl hx)
    · obtain ⟨h1, h2, h3⟩ := h.past.poolByte hc hq
      refine hso q fun hx ↦ ?_
      rcases hx with hx | hx | hx | hx | hx
      · have hx : scratch c.m c.S q := hx
        exact h1 (by unfold scratch scratchRet InRange at *; omega)
      · exact h.off h2 hx
      · exact h2 (h.past.unm hx)
      · exact h3 ⟨_, Fn.Pre.res_mem, hx⟩
      · exact h3 ⟨_, Fn.Pre.it_mem, hx⟩
    · exact (h.past.poolByte hc (.inl hm)).2.1 (hfr b hb q hq)
    · exact (h.live _ (hsb hx)).2.2 i hi rfl
    · refine (h.live _ (hsb hx)).2.1 ?_
      have := (hc.poolReady.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi
      rw [h.past.rt.2.2.2.2.2.2.2.2]
      exact this.1
  have P := (h.past.mono (Y := fun q ↦ InRange c.it 1 q ∨ InRange (NativeRustcX64.reg c.m .rdi) 88 q) fun _ h ↦ .inl h).quiet quiet
    (fun b hb ↦ .inl (h.live _ (hsb hb)).2.1) (fun q hq hn ↦ t5 q hq hn) (hso.mono fun q hq ↦ ?_)
  · have hext : 0 < c.w → (ext, 2560000 * c.w) ∈ c.blocks ext sv := fun hw ↦ by simp [Fn.blocks, hw]
    have hne : 0 < c.w → (ext, 2560000 * c.w) ∉ c.slotB sv := fun hw hx ↦ by
      have := congrArg Prod.snd (hsl hx).2
      simp only at this
      omega
    have hrb : ∀ b, b ∈ resultBlocks vp ext pad c.w c.padded ↔ b ∈ bs ∨ (0 < c.w ∧ b = (ext, 2560000 * c.w)) := fun b ↦ by
      have hp : (if c.padded = true then [(pad, 2560000)] else []) = Tail.padBs (c.tail σ2 ext sv s) pad := by
        unfold Tail.padBs Fn.padded
        simp only [decide_eq_true_eq]
        rfl
      unfold resultBlocks
      rw [hp]
      simp only [bs, List.mem_cons, List.mem_append]
      by_cases hw : 0 < c.w
      · simp [hw]; tauto
      · simp [hw]
    refine ⟨vp, pad, σ3, ⟨P, fun b hb hn ↦ ?_, fun b hb ↦ ?_, hit, fun q hw hq ↦ ?_⟩, hdf, hsv.regs, hv0, hv8, hw1, hw2, hpad⟩
    · obtain ⟨hb1, hb2⟩ := (hlive b).1 hb
      rcases hb1 with hb1 | hb1
      · exact .inl ((hrb b).2 (.inl hb1))
      · refine (h.new b hb1 hn).imp_left fun hx ↦ (hrb b).2 (.inr ?_)
        rcases List.mem_append.mp hx with hx | hx
        · exact absurd hx hb2
        · split at hx
          · next hw => exact ⟨hw, List.mem_singleton.mp hx⟩
          · cases hx
    · rcases (hrb b).1 hb with hb1 | ⟨hw, rfl⟩
      · exact ⟨(hlive b).2 ⟨.inl hb1, fun hx ↦ hbn b hb1 (h.live _ (hsb hx)).1⟩, hbr b hb1⟩
      · exact ⟨(hlive _).2 ⟨.inr (h.live _ (hext hw)).1, hne hw⟩, fun q hq ↦
          h.past.new (h.live _ (hext hw)).1 (.inl (h.live _ (hext hw)).2.1) hq⟩
    · -- the extent's bytes stay
      have hm := (h.live _ (hext hw)).1
      have hr := h.past.new hm (.inl (h.live _ (hext hw)).2.1) hq
      refine Eq.trans (hso q fun hx ↦ ?_) (h.vals q hw hq)
      have hms : (s.dmem.get? q).isSome := by rw [h.vals q hw hq]; rfl
      rcases hx with hx | hx | hx | hx | hx
      · have hx : scratch c.m c.S q := hx
        exact hc.stk_disp (by unfold scratch scratchRet InRange at *; omega) (rtMem_disp hr)
      · rcases hown q hx with hx | ⟨b, hb, hx⟩
        · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hq
          exact hla2.1 _ hm j hj hx
        · exact live_not_both hla2 hm (h.live _ (hsb hb)).1 (fun e ↦ hne hw (e ▸ hb)) hq hx
      · exact some_none hms hx
      · exact hc.rs_disp Fn.Pre.res_mem hx (LocalJob.mapped_at hmr hx) (rtMem_disp hr)
      · exact hc.rs_disp Fn.Pre.it_mem hx (LocalJob.mapped_at hmi hx) (rtMem_disp hr)
  · rcases hq with hq | hq | hq | hq | hq
    · exact .inl hq
    · exact (hown q hq).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inr (.inr hq))))
    · exact .inr (.inr (.inr (.inr (.inl hq))))

end

end ProverAsm.Witness.X64.FromCommitted
