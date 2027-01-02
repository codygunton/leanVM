module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldBase
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec

/-!
# `slot_sumcheck`'s `fold`: the calls of `next`

- `nextEff`: a call of `next` from the frame (its result at `Fb + ro`, its iterator at `Fb + io`)
  as a callee's effect at a cut: it writes them and its stack below the frame.
- `Run.next`: the run across `next`.
- `edgeEntry`: from the entry, the iterator built, the first `next`, to `f1C`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre Area item pairAt FmAt NextPre NextPost NextSpec
  nextTable)

set_option Elab.async false

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T cp : BitVec 64}
  {tab : List E} {c : E} {m0 d : MachineData}

/-- An address in the frame as a number, by the frame's base. -/
theorem fb_add' (hn : Nums S m0 T cp tab) {o : Nat} (ho : o < 408) :
    (Fb m0 + BitVec.ofNat 64 o).toNat = (Fb m0).toNat + o :=
  toNat_add_of_lt (by have := fb_eq hn; have := hn.top; omega)

/-- `InRange` in the frame, by the frame's base. -/
theorem inRange_fb' (hn : Nums S m0 T cp tab) {o n : Nat} (ho' : o < 408) (ho : o + n ≤ 408)
    {p : BitVec 64} : InRange (Fb m0 + BitVec.ofNat 64 o) n p ↔
      (Fb m0).toNat + o ≤ p.toNat ∧ p.toNat < (Fb m0).toNat + o + n := by
  have := fb_eq hn; have := hn.top
  rw [inRange_num (fb_add' hn ho') (by omega)]

/-- The `8` bytes below RSP at a call from the frame. -/
theorem scratch8 (hn : Nums S m0 T cp tab) (hS : 8 ≤ S) (hr : rspOf d = Fb m0) {p : BitVec 64}
    (h : scratch d 8 p) : (Fb m0).toNat ≤ p.toNat + 8 ∧ p.toNat < (Fb m0).toNat := by
  have h1 := fb_eq hn
  have h2 := bot_eq hn
  have hb : (rspOf d - BitVec.ofNat 64 8).toNat + 8 = (Fb m0).toNat := by
    rw [hr, toNat_sub_of_le (by omega)]; omega
  unfold scratch at h
  rw [inRange_num rfl (by have := hn.top; omega)] at h
  omega

/-- **A call of `next`** from the frame, RSP the frame's base, its result at `Fb + ro` and its
iterator at `Fb + io`: what it writes as a callee's effect at a cut (`CallEff`), its stack below
the frame the footprint. -/
theorem nextEff (hpre : FoldPre rt S σ T cp tab c m0) {env : Env}
    (hr : env.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)])
    {d1 d2 : MachineData} (hrsp : rspOf d1 = Fb m0) {ro io : Nat}
    (hro : reg d1 .rdi = Fb m0 + BitVec.ofNat 64 ro) (hio : reg d1 .rsi = Fb m0 + BitVec.ofNat 64 io)
    (hro4 : ro + 32 ≤ 400) (hio4 : io + 120 ≤ 400) (hsv : Saved d1 d2)
    (hso : SameOutside d1.dmem d2.dmem (fun p ↦ scratch d1 8 p ∨ InRange (reg d1 .rdi) 32 p ∨
      InRange (reg d1 .rsi) 120 p)) {B : Cut2} {g' : Nat → BitVec 64} :
    CallEff env (Out S σ m0) m0 B g' 3 [(0, ro, ro + 32), (0, io, io + 120)] (scratch d1 8) d1 d2 (rtRel σ.own) := by
  have hn := hpre.nums
  have hS := hpre.hS
  have h1 := fb_eq hn
  have h2 := bot_eq hn
  have hr0 : env.regions[0]? = some (Fb m0, 408) := by rw [hr]; rfl
  refine CallEff.toRel ⟨fun a ha ↦ hso a fun h ↦ ha ?_, fun a h ↦ ?_, fun r b n hb i hi h ↦ ?_, hsv.2, hsv.1⟩
  · rcases h with h | h | h
    · exact .inr (.inl h)
    · rw [hro, inRange_fb' hn (by omega) (by omega)] at h
      exact .inl ⟨(0, ro, ro + 32), List.mem_cons_self, _, _, hr0, by simp only; omega,
        by simp only; omega⟩
    · rw [hio, inRange_fb' hn (by omega) (by omega)] at h
      exact .inl ⟨(0, io, io + 120), List.mem_cons_of_mem _ List.mem_cons_self, _, _, hr0,
        by simp only; omega, by simp only; omega⟩
  · have := scratch8 hn hS hrsp h
    refine .inl (.inr ?_)
    rw [callee_num hn]
    omega
  · have hs := scratch8 hn hS hrsp h
    rw [hr] at hb
    have hr3 : r < 3 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at hb
      cases hb
    interval_cases r <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · rw [fb_add' hn hi] at hs
      omega
    · have ho := hpre.out.2.2.1
      have hoi : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i :=
        toNat_add_of_lt (by have := hpre.out.2.1; unfold NoWrap at this; omega)
      unfold Apart at ho
      rw [hoi] at hs
      rcases ho with ho | ho <;> omega
    · refine hpre.rt.2.2.2.2.2 "malloc" (by simp [runtimeSyms]) i hi ?_
      generalize gotAddr "malloc" + BitVec.ofNat 64 i = q at hs ⊢
      rw [scratchRet_num hn]
      omega

/-- **The run across `next`**, called from the frame. -/
theorem Run.next (hpre : FoldPre rt S σ T cp tab c m0) {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (h : Run rt S σ m0 bl d1) (hrsp : rspOf d1 = Fb m0) {ro io : Nat}
    (hro : reg d1 .rdi = Fb m0 + BitVec.ofNat 64 ro) (hio : reg d1 .rsi = Fb m0 + BitVec.ofNat 64 io)
    (hro4 : ro + 32 ≤ 400) (hio4 : io + 120 ≤ 400) (hsv : Saved d1 d2)
    (hso : SameOutside d1.dmem d2.dmem (fun p ↦ scratch d1 8 p ∨ InRange (reg d1 .rdi) 32 p ∨
      InRange (reg d1 .rsi) 120 p)) : Run rt S σ m0 bl d2 := by
  have hn := hpre.nums
  have hS := hpre.hS
  have h1 := fb_eq hn
  have h2 := bot_eq hn
  refine Run.step hpre h hsv.2 hso fun p hp ↦ .inl (.inl ?_)
  rw [scratch_num hn]
  rcases hp with hp | hp | hp
  · have := scratch8 hn hS hrsp hp
    omega
  · rw [hro, inRange_fb' hn (by omega) (by omega)] at hp
    omega
  · rw [hio, inRange_fb' hn (by omega) (by omega)] at hp
    omega


end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
