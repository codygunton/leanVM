module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Steps
public import Bridge.ProverAsm.Statement.RawVec

/-!
# The walk of a function that allocates: callees that hand out or grow a block

- `Eff.gain`: a callee that returns with new blocks, as a contract with `LiveSwap` and `Fresh` says it.
- `Eff.grown`: a callee that grows a `RawVec` of the function's (`GrownPost`).
- `HAt.tail`: the end of a function that tail-calls `free`.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.TranscriptTier (LiveSwap VecHdr)
open ProverAsm.Statement.RawVec (GrownPost RawVecAt)

public section

section
variable [Kraken.Labels] {x : Fx} {new kp nw : List (BitVec 64 × Nat)} {d d' : MachineData} {Sg : Nat}

/-- **The effect of a call that hands out the blocks `nw`** and writes `G`, bytes that the function may write. -/
theorem Eff.gain (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) {σ σ' : RtState} (hh : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d)
    (hdf : d.df = false) {G : BitVec 64 → Prop} (hpost : RtPost x.rt Sg σ σ' G d d') (hng : NoGift σ σ' d) (hl : LiveSwap σ σ' [] nw)
    (hf : ∀ c ∈ nw, ProverAsm.Statement.Commit.X64.Fresh Sg σ σ' d d' c.1 c.2) (hG : ∀ q, G q → x.St q ∨ ∃ c ∈ new, InRange c.1 c.2 q) (hdf' : d'.df = false) :
    Eff x new (nw ++ new) d d' G := by
  have hob : ∀ {q}, σ.own q ∨ (d.dmem.get? q).isNone → HeapBase x.σ0 x.m0 x.gv q := fun h ↦ h.elim (hh.own _) hh.none
  have hh' : Heap x.rt x.σ0 x.m0 x.St x.gv (nw ++ new) [] σ' d' := by
    refine hh.call hpost (fun _ h ↦ h) (fun q hq ↦ .inl (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1)) (fun q hq ↦ (hG q hq).elim .inr fun ⟨c, hc, h⟩ ↦ .inl (hh.base c hc q h))
      (fun _ h ↦ h.elim) (fun q _ ho ↦ hob (hng q ho)) (fun b ↦ ?_) (fun b hb q hq ↦ ?_) (fun b hb h ↦ ?_) fun _ h ↦ by cases h
    · rw [hl b, hh.live b, List.mem_append]
      simp only [List.not_mem_nil, not_false_eq_true, and_true]
      tauto
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨i, hi, rfl⟩ := exists_off hq
        exact hob (((hf b hb).1.2.2 i hi).1.imp_right fun h ↦ h.resolve_right id)
      · exact hh.base b hb q hq
    · rcases List.mem_append.mp hb with hb | hb
      · exact (hf b hb).2.2 ((hh.live b).mpr (.inl h))
      · exact hh.fresh b hb h
  exact Eff.rt hx hr hS hh hdf hpost hh' hdf' (fun _ h ↦ h) fun _ h ↦ List.mem_append_right _ h

/-- **The effect of a call that grows a `RawVec`** at `a`, whose block is `c`: another block may be in its place, and it holds the old block's bytes. -/
theorem Eff.grown (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) {σ : RtState} (hh : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d) (hdf : d.df = false)
    {size align keep : Nat} {h : VecHdr} {C : Nat → Prop} (hpost : GrownPost size align x.rt Sg σ h C keep d d') (h0 : h.cap ≠ 0) (hC : ∀ n, C n → 0 < n) {c : BitVec 64 × Nat}
    (hcb : (h.ptr, size * h.cap.toNat) = c) (hc : c ∈ new) (hk : ∀ y, y ∈ kp ↔ y ∈ new ∧ y ≠ c) (ha : ∀ q, InRange (reg d .rdi) 16 q → x.St q) :
    ∃ h' : VecHdr, Eff x kp ((h'.ptr, size * h'.cap.toNat) :: kp) d d' (fun q ↦ InRange (reg d .rdi) 16 q ∨ InRange c.1 c.2 q) ∧ RawVecAt d'.dmem (reg d .rdi) h' ∧ C h'.cap.toNat ∧
      size * h'.cap.toNat < 2 ^ 63 ∧ h'.ptr.toNat % align = 0 ∧ BytesAt d'.dmem h'.ptr (bytesOf d.dmem h.ptr (size * keep)) := by
  have hb : ∀ {h : VecHdr}, h.cap ≠ 0 → h.block size = [(h.ptr, size * h.cap.toNat)] := fun h ↦ ite_eq_right h
  obtain ⟨σ', h', hpost, hv, hcp, hsz, hal, hlv, hby, hl, hmv, hno, -, -, hdf'⟩ := hpost
  have h0' : h'.cap ≠ 0 := fun e ↦ by have := hC _ hcp; rw [e] at this; exact absurd this (by decide)
  rw [hb h0, hcb] at hpost hl hmv
  rw [hb h0'] at hlv hl hmv
  have hin : ∀ q, InRegions [c] q ↔ InRange c.1 c.2 q := fun q ↦ ⟨fun ⟨r, hr, h⟩ ↦ by rwa [List.mem_singleton.mp hr] at h, fun h ↦ ⟨c, List.mem_singleton_self _, h⟩⟩
  have hclv := hh.mem_live hc
  have hob : ∀ {q}, σ.own q ∨ (d.dmem.get? q).isNone → HeapBase x.σ0 x.m0 x.gv q := fun h ↦ h.elim (hh.own _) hh.none
  generalize hc' : (h'.ptr, size * h'.cap.toNat) = c' at hlv hl hmv ⊢
  have hlive : ∀ y, y ∈ σ'.live ↔ y = c' ∨ (y ∈ σ.live ∧ y ≠ c) := fun y ↦ by
    rw [hl]
    show y ∈ c' :: σ.live.erase c ↔ _
    rw [List.mem_cons, mem_live_erase hh.rtAt.2.1 hclv]
  have hcase : c' = c ∨ c' ∉ σ.live ∧ ∀ q, InRange c'.1 c'.2 q → HeapBase x.σ0 x.m0 x.gv q := by
    by_cases hcc : c' = c
    · exact .inl hcc
    have hH := (hmv.resolve_left fun e ↦ hcc (List.head_eq_of_cons_eq e)) c' (List.mem_singleton_self _)
    refine .inr ⟨fun hl ↦ ?_, fun q hq ↦ ?_⟩
    · have hm := hh.rtAt.2.1.2.2 c' hl
      have h1 := hm.2.2.2.2.1
      rcases (hH.2.2 0 h1).1 with h | h | h
      · exact hh.rtAt.2.1.1 c' hl 0 h1 h
      · have := hm.1 0 h1; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
      · exact hh.off_block hl hclv hcc (inRange_lt h1) ((hin _).mp h)
    · obtain ⟨i, hi, rfl⟩ := exists_off hq
      rcases (hH.2.2 i hi).1 with h | h | h
      · exact hob (.inl h)
      · exact hob (.inr h)
      · exact hh.base c hc _ ((hin _).mp h)
  have hh' : Heap x.rt x.σ0 x.m0 x.St x.gv (c' :: kp) [] σ' d' := by
    refine hh.call hpost (fun _ h ↦ h) (fun q hq ↦ .inl (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1)) (fun q hq ↦ hq.elim (fun h ↦ .inr (ha q h)) fun h ↦ .inl (hh.base c hc q ((hin q).mp h)))
      (fun q h ↦ hh.base c hc q ((hin q).mp h)) (fun q hq ho ↦ hq.elim (fun h ↦ absurd ho (hno q ⟨_, List.mem_singleton_self _, h⟩)) fun h ↦ hh.base c hc q ((hin q).mp h)) (fun y ↦ ?_)
      (fun y hy q hq ↦ ?_) (fun y hy h ↦ ?_) fun _ h ↦ by cases h
    · rw [hlive y, hh.live y, List.mem_cons, hk y]
      have hf := hh.fresh c hc
      constructor
      · rintro (h | ⟨h | h, h2⟩)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr ⟨h, h2⟩)
      · rintro (h | h | h)
        · exact .inr ⟨.inl h, fun e ↦ hf (e ▸ h)⟩
        · exact .inl h
        · exact .inr ⟨.inr h.1, h.2⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · rcases hcase with h | h
        · exact hh.base c hc q (h ▸ hq)
        · exact h.2 q hq
      · exact hh.base y ((hk y).mp hy).1 q hq
    · rcases List.mem_cons.mp hy with rfl | hy
      · rcases hcase with h' | h'
        · exact hh.fresh c hc (h' ▸ h)
        · exact h'.1 ((hh.live y).mpr (.inl h))
      · exact hh.fresh y ((hk y).mp hy).1 h
  refine ⟨h', ?_, hv, hcp, hsz, hal, hby⟩
  rw [hc']
  have hE := Eff.rt (kp := kp) hx hr hS hh hdf hpost hh' hdf' (fun y hy ↦ ((hk y).mp hy).1) fun _ h ↦ List.mem_cons_of_mem _ h
  exact ⟨hE.saved, hE.hp, hE.keep, fun q hq hn ↦ hE.same q hq fun h ↦ hn (h.imp_right (hin q).mp)⟩

end

end

end ProverX64V3Clmul.Whir.Open.HeapWalk
