module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Give
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Enter
import ProverAsm.Heavy

/-!
# The walk of a function that allocates: a stretch of its code as a function of its own

A stretch that makes no call, works on one block `c` and reads one word of the frame is walked as a function with no frame (`Fx.inner`), with cuts of its own.

- `inner_ok`: that function finds what it needs. `inner_done`: what it did, for the outer function.
- `HAt.again`: the outer function is at a cut again.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)

@[expose] public section

/-- The state `d` as the function finds it: RSP at a return address, `n` in RCX and the address `w` in RDX. -/
def innerM (d : MachineData) (w n : BitVec 64) : MachineData :=
  { d with regs := { d.regs with rsp := .ofBitVec (rspOf d - 8#64), rcx := .ofBitVec n, rdx := .ofBitVec w } }

/-- **The stretch as a function**: it reads the word at `w`, and the block `c` is its own. -/
def Fx.inner (x : Fx) (σ : RtState) (d : MachineData) (w n : BitVec 64) (c : BitVec 64 × Nat) : Fx := ⟨x.rt, σ, innerM d w n, 0, 0, InRange w 8, fun _ ↦ False, [c]⟩

end

public section

section
variable [Host] {x : Fx} {k : Nat} {new kp : List (BitVec 64 × Nat)} {σ : RtState} {d : MachineData} {w n : BitVec 64} {c : BitVec 64 × Nat}

theorem inner_ok (hx : Ok x) (hh : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d) (hdf : d.df = false) (hr : rspOf d - 8#64 = rspOf x.m0 - BitVec.ofNat 64 x.F) (hc : c ∈ new) (hw : ∀ q, InRange w 8 q → x.Fr q)
    (hw' : ∀ q, InRange w 8 q → ¬ scratchRet (innerM d w n) 0 q) : Ok (x.inner σ d w n c) ∧ Hp (x.inner σ d w n c) [c] d := by
  have hh' : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ (innerM d w n) := hh.congr hx.st rfl
  have hS : 0 + x.F ≤ x.S := by have := hx.room; omega
  obtain ⟨c1, c2⟩ := hx.callee (Sg := 0) (d := innerM d w n) hr hS hh' hdf
  have hob : ∀ {q}, HeapBase σ (innerM d w n) [c] q → HeapBase x.σ0 x.m0 x.gv q := fun h ↦ by
    rcases h with h | h | ⟨b, hb, h⟩
    · exact hh'.own _ h
    · exact hh'.none h
    · obtain rfl := List.mem_singleton.mp hb
      exact hh'.base b hc _ h
  have hst : ∀ {q}, (x.inner σ d w n c).St q → x.St q := fun h ↦ h.elim (fun h ↦ .inl ((hx.low (d := innerM d w n) hr hS).2 h)) False.elim
  have ok : Ok (x.inner σ d w n c) :=
    { stk := c1.1, room := Nat.le_refl _, al := c2.1, fal := rfl, st := fun q hq ↦ ⟨fun h ↦ (hx.st q (hst hq)).1 (hob h), (hx.st q (hst hq)).2⟩, wr := fun _ h ↦ h.elim
      rd := fun q hq ↦ ⟨fun h ↦ (hx.st q (.inl (hx.fr (hw q hq)))).1 (hob h), fun h ↦ h.elim (hw' q hq) False.elim⟩ }
  refine ⟨ok, ?_⟩
  obtain ⟨⟨σ', h1⟩, h2⟩ := Hp.start (x := x.inner σ d w n c) hh'.rtAt (fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; exact hh.mem_live hc) hdf
  exact ⟨⟨σ', h1.congr ok.st rfl⟩, hdf⟩

/-- **What the stretch did**: it holds its block still, and of the frame and the other live bytes it changed none. -/
theorem inner_done (hx : Ok x) (hh : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d) (hdf : d.df = false) (hr : rspOf d - 8#64 = rspOf x.m0 - BitVec.ofNat 64 x.F) (hc : c ∈ new) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hy : Ok (x.inner σ d w n c)) (h : HAt (x.inner σ d w n c) k B [c] P g st)
    (hsv : ∀ r, calleeSaved r = true → st.data.regs.get64 r = d.regs.get64 r) (hk : ∀ y, y ∈ kp ↔ y ∈ new ∧ y ≠ c) :
    Hp x (c :: kp) st.data ∧ ∀ q, x.Fr q ∨ Live x kp q → ¬ InRange c.1 c.2 q → st.data.dmem.get? q = d.dmem.get? q := by
  have hh' : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ (innerM d w n) := hh.congr hx.st rfl
  have hS : 0 + x.F ≤ x.S := by have := hx.room; omega
  have hsv' : ∀ r, calleeSaved r = true → st.data.regs.get64 r = (x.inner σ d w n c).m0.regs.get64 r := fun r hr' ↦ (hsv r hr').trans (by cases r <;> first | rfl | exact absurd hr' (by decide))
  have hsw := Hp.swapped h.hp hsv' fun q hq ↦ by
    obtain ⟨⟨σ', h1⟩, -⟩ := h.hp
    by_cases h8 : (x.inner σ d w n c).Fr q
    · refine h.at2.frame q fun hm ↦ ?_
      rcases hm with hm | hm | hm | hm
      · have := h.regs.dirty
        rw [this] at hm
        obtain ⟨p, hp, bb, sz, -, e1, e2⟩ := hm
        obtain rfl := List.mem_singleton.mp hp
        exact absurd e2 (by simp only [Fx.inner]; omega)
      · exact hm
      · exact hm (.inl h8)
      · exact hq (.inr (.inr (.inr (.inl hm))))
    · refine h1.same q fun hm ↦ ?_
      rcases hm with (hm | hm | hm) | hm | hm
      · exact hq (.inl hm)
      · exact hq (.inr (.inr (.inr (.inl hm))))
      · exact hq (.inr (.inr (.inr (.inr hm))))
      · exact h8 (by
          have := (hy.scrR q).mp hm
          unfold Fx.Fr
          simp only [Fx.inner] at this ⊢
          omega)
      · exact hm
  obtain ⟨hE, -⟩ := Eff.swap hx (d := innerM d w n) hr hS hh' hdf hsw (kp := kp) (fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; exact hc) (fun y ↦ by rw [show (x.inner σ d w n c).gv = [c] from rfl, List.mem_singleton]; exact hk y)
    fun _ h ↦ h.elim
  refine ⟨hE.hp, fun q hq hn ↦ hE.same q hq fun hW ↦ hW.elim False.elim fun ⟨b, hb, hq'⟩ ↦ hn ?_⟩
  obtain rfl := List.mem_singleton.mp hb
  exact hq'

end

section
variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new new' kp : List (BitVec 64 × Nat)} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}

/-- **The function is at a cut again**, after a stretch that left the frame's known words; other words that the cut knows are in memory. -/
theorem HAt.again (h : HAt x k A new P g st) (hx : Ok x) (hp : Hp x new' st'.data) (hs : ∀ q, x.Fr q ∨ x.Rd q → st'.data.dmem.get? q = st.data.dmem.get? q) (hg : ∀ j < 18, g' j = g j) (hR : Regs x B new' g')
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hv : B.vregs = []) (hr : ∀ p ∈ B.regs, st'.data.regs.get64 p.1 = p.2.eval (B.envAt k g' st'.data))
    (hw : ∀ w ∈ B.words, (w ∈ A.words ∧ (B.envAt k g' st'.data).base w.r = (A.envAt k g st.data).base w.r ∧ w.v.eval (B.envAt k g' st'.data) = w.v.eval (A.envAt k g st.data) ∧
      ∀ i < w.n, x.Fr ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) ∨ x.Rd ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i))) ∨
      ∀ i < w.n, st'.data.dmem.get? ((B.envAt k g' st'.data).base w.r + BitVec.ofNat 64 (w.off + i)) = some (NativeRustcX64.Sym.byteOf (w.v.eval (B.envAt k g' st'.data)) i))
    (hl : ∀ p ∈ B.labels, (B.envAt k g' st'.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) (ha : AliasOk k B g' st'.data)
    (hP : P' g' st'.data) : HAt x k B new' P' g' st' := by
  have hf := h.at2.fixed
  refine .start hx ⟨fun r ↦ (hg _ (by cases r <;> decide)).trans (hf.regs r), (hg 16 (by decide)).trans hf.ret, by rw [hg 17 (by decide)]; exact hf.base⟩ hp hR hpc hv hr (fun w hw' i hi ↦ ?_) hl ha (fun q hq ↦ ?_) hP
  · obtain ⟨w1, w2, w3, w4⟩ | h := hw w hw'
    case inr => exact h i hi
    rw [w2, w3, hs _ (w4 i hi)]
    exact h.at2.m.known w w1 i hi
  · have hq' : x.Fr q ∨ x.Rd q := Classical.byContradiction fun h ↦ hq (.inr h)
    refine (hs q hq').trans (h.at2.frame q fun hm ↦ ?_)
    rcases hm with hm | hm | hm | hm
    · rw [h.regs.dirty] at hm
      exact hq (.inl (h.limF hx hm).1)
    · exact hm
    · exact hq (.inr hm)
    · have hb : ¬ HeapBase x.σ0 x.m0 x.gv q := hq'.elim (fun h ↦ (hx.st q (.inl (hx.fr h))).1) fun h ↦ (hx.rd q h).1
      have := (h.hp.mapped hb).1
      unfold Unm at hm
      rw [Option.isNone_iff_eq_none.mp hm] at this
      cases this

end

end

end ProverX64V3Clmul.Whir.Open.HeapWalk
