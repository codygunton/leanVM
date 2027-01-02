module

public import ProverAsm.Bus.X64.Sort.Cells.Call
import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A function over cells: its contract, its frame, its calls

`FnPre`: the entry of a function that works on a context's areas, with `S` bytes of stack; the context's frame is the return address alone. `FnPost`: its return: the same areas, the callee-saved registers and RSP as the ABI has them.
`Body`: what the function's own context has all along. `FnPre.body` goes into it, `Body.ret` out of it, `Body.call` through the call of another such function, `Body.memcpy` through a copy between the slice and the scratch.
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The context with a frame of `F` bytes below the return address at `R`. -/
def Ctx.frame (Y : Ctx) (R : BitVec 64) (F : Nat) (h1 h2 q : Nat) : Ctx := { Y with fb := R - BitVec.ofNat 64 F, F := F + 8, hi := R.toNat + 8, h1 := h1, h2 := h2, q := q }

/-- The context with another word behind the ancestor's pivot. -/
def Ctx.anc (Y : Ctx) (x : Option (BitVec 64)) : Ctx := { Y with an := x.getD 0, hasAn := x.isSome }

variable [Host]

/-- What a context has in the memory `d`, RSP at the function's entry `R`, `S` bytes of stack below it. -/
structure Base (rt : Runtime) (S : Nat) (Y : Ctx) (R : BitVec 64) (d : DataMem) : Prop where
  ok : Y.Ok
  hi : Y.hi = R.toNat + 8
  room : Y.lo + S ≤ R.toNat
  stack : ∀ p : BitVec 64, Y.lo ≤ p.toNat → p.toNat < Y.hi → (d.get? p).isSome
  align : R.toNat % 16 = 8
  data : rt.DataOk Y.W d
  gotl : Y.got = (Kraken.label! "memcpy@GOTPCREL").toBitVec

/-- **A function's entry.** -/
structure FnPre (rt : Runtime) (S : Nat) (Y : Ctx) (A : Abs) (m : MachineData) : Prop where
  base : Base rt S Y (A.r .rsp) m.dmem
  rel : Rel Y A m m
  fr : Y = Y.frame (A.r .rsp) 0 0 0 8
  got : A.M .g = (Kraken.label! "memcpy").toBitVec

/-- **A function's return.** -/
structure FnPost (Y : Ctx) (A A' : Abs) (m : MachineData) (st : MachineState) : Prop where
  rel : Rel Y A' m st.data
  pc : st.pc = retOf m
  rsp : A'.r .rsp = A.r .rsp + 8#64
  saved : ∀ r, calleeSaved r = true → A'.r r = A.r r

/-- **What a function's own context has.** -/
structure Body (rt : Runtime) (S F : Nat) (Z : Ctx) (R : BitVec 64) (m : MachineData) : Prop where
  base : Base rt S Z R m.dmem
  fb : Z.fb = R - BitVec.ofNat 64 F
  F' : Z.F = F + 8
  le : F ≤ S
  eight : F % 8 = 0

/-- The state with the address that a call pushes. -/
def Abs.ret (A : Abs) (i : Nat) : Abs := { A with x := (Host.addrOf i).toBitVec }

end

public section

variable [Host] {rt : Runtime} {S F : Nat} {Y Z : Ctx} {A B : Abs} {m d d' : MachineData} {R : BitVec 64}

theorem Rel.ret (h : Rel Y A m d) (i : Nat) : Rel Y (A.ret i) m d := ⟨h.regs, h.mem, h.df, h.same, h.kept⟩

omit [Host] in
theorem frame_ok {h1 h2 q : Nat} (h : Y.Ok) (hi : Y.hi = R.toNat + 8) (hlo : Y.lo + F ≤ R.toNat) (h2F : h2 ≤ F + 8) : (Y.frame R F h1 h2 q).Ok := by
  have hw := h.hw
  have e : (R - BitVec.ofNat 64 F).toNat = R.toNat - F := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := R.isLt; omega
  exact { vw := h.vw, bw := h.bw, vs := h.vs, bs := h.bs, kw := h.kw, aw := h.aw, gw := h.gw, hw := by show R.toNat + 8 ≤ 2 ^ 64; omega, flo := by show Y.lo ≤ (R - BitVec.ofNat 64 F).toNat; omega
          fhi := by show (R - BitVec.ofNat 64 F).toNat + (F + 8) ≤ R.toNat + 8; omega
          h2F := h2F, vb := h.vb, vk := h.vk, bk := h.bk, va := h.va, ba := h.ba, vg := h.vg, bg := h.bg
          sv := by have := h.sv; rw [Ctx.Off, hi] at this; exact this
          sb := by have := h.sb; rw [Ctx.Off, hi] at this; exact this
          sk := fun p hp ↦ by have := h.sk p hp; rw [Ctx.Off, hi] at this; exact this
          sa := fun ha ↦ by have := h.sa ha; rw [Ctx.Off, hi] at this; exact this
          sg := by have := h.sg; rw [Ctx.Off, hi] at this; exact this }

omit [Host] in
theorem frame_W {h1 h2 q : Nat} (hi : Y.hi = R.toNat + 8) (p : BitVec 64) : (Y.frame R F h1 h2 q).W p ↔ Y.W p := by
  simp only [Ctx.W, Ctx.frame, hi]

/-- **Into the function's own context**: a frame of `F` bytes. -/
theorem FnPre.body (h : FnPre rt S Y A m) {h1 h2 q : Nat} (hF : F ≤ S) (h8 : F % 8 = 0) (h2F : h2 ≤ F + 8) :
    Body rt S F (Y.frame (A.r .rsp) F h1 h2 q) (A.r .rsp) m ∧ ∃ B : Abs, Rel (Y.frame (A.r .rsp) F h1 h2 q) B m m ∧ (∀ r, B.r r = A.r r) ∧ (∀ i < Y.N, B.M (.v i) = A.M (.v i)) ∧ (∀ i < Y.NB, B.M (.b i) = A.M (.b i)) ∧
      (∀ p ∈ Y.P, B.M (.k p) = A.M (.k p)) ∧ B.M .g = A.M .g ∧ (Y.hasAn = true → B.M .a = A.M .a) ∧ Int64.ofBitVec (B.M (.f F)) = retOf m := by
  have b := h.base
  have hr := b.room
  have hok := frame_ok (h1 := h1) (h2 := h2) (q := q) (F := F) b.ok b.hi (by omega) h2F
  have e : (A.r .rsp - BitVec.ofNat 64 F).toNat = (A.r .rsp).toNat - F := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (A.r .rsp).isLt; omega
  have hw := b.ok.hw
  have hhi := b.hi
  refine ⟨⟨⟨hok, rfl, b.room, fun p h1 h2 ↦ b.stack p h1 (by rw [b.hi]; exact h2), b.align, fun p x hx ↦ ?_, b.gotl⟩, rfl, rfl, hF, h8⟩, ?_⟩
  · have := b.data p x hx
    exact ⟨this.1, fun hW ↦ this.2 ((frame_W b.hi p).mp hW)⟩
  · obtain ⟨B, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h.rel.enter (Z := Y.frame (A.r .rsp) F h1 h2 q) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun ha i hi ↦ by
        have := h.rel.mem .a ⟨rfl, ha⟩ i hi
        show (m.dmem.get? (Y.an + _)).isSome
        rw [show Y.an = Y.addr .a from rfl, this]; rfl) (fun i hi ↦ by
        have hi : i < F + 8 := hi
        have e9 : (A.r .rsp - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat = (A.r .rsp).toNat - F + i := by rw [toNat_add_ofNat _ _ (by omega), e]
        exact b.stack _ (by show _ ≤ (A.r .rsp - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat; omega) (by show (A.r .rsp - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat < _; omega)) h2F
    refine ⟨B, e1, fun r ↦ (e2 r).trans (h.rel.regs r), e3, e4, e5, e6, fun ha ↦ ?_, ?_⟩
    · rw [e7, ← h.rel.word_eq (l := .a) ⟨rfl, ha⟩ rfl]; rfl
    · rw [e8, show (Y.frame (A.r .rsp) F h1 h2 q).fb + BitVec.ofNat 64 F = rspOf m from (BitVec.sub_add_cancel _ _).trans (h.rel.regs .rsp).symm]
      refine (ret_eq fun i hi ↦ ?_).symm
      have e9 : (A.r .rsp + BitVec.ofNat 64 i).toNat = (A.r .rsp).toNat + i := toNat_add_ofNat _ _ (by omega)
      rw [show rspOf m = A.r .rsp from h.rel.regs .rsp]
      exact b.stack _ (by omega) (by omega)

/-- **Out of the function**: at the return address, with RSP above it. -/
theorem FnPre.ret (h : FnPre rt S Y A m) {h1 h2 q : Nat} {st : MachineState} (hR : Rel (Y.frame (A.r .rsp) F h1 h2 q) B m st.data) (hpc : st.pc = retOf m) (hsp : B.r .rsp = A.r .rsp + 8#64)
    (hsv : ∀ r, calleeSaved r = true → B.r r = A.r r) :
    ∃ A', FnPost Y A A' m st ∧ (∀ i < Y.N, A'.M (.v i) = B.M (.v i)) ∧ (∀ r, A'.r r = B.r r) ∧ ∀ i < Y.NB, A'.M (.b i) = B.M (.b i) := by
  have b := h.base
  obtain ⟨A', e1, e2, e3⟩ := Rel.make (Y := Y) (m0 := m) hR.df (fun p hp ↦ hR.same p fun hW ↦ hp ((frame_W b.hi p).mp hW)) hR.kept fun l hl i hi ↦ hR.kept _ (by rw [h.rel.mem l hl i hi]; rfl)
  refine ⟨A', ⟨e1, hpc, ?_, fun r hr ↦ ?_⟩, fun i hi ↦ ?_, fun r ↦ ?_, fun i hi ↦ ?_⟩
  · rw [e2, hR.regs, hsp]
  · rw [e2, hR.regs, hsv r hr]
  · rw [e3 _ rfl, ← hR.word_eq (l := .v i) hi rfl]; rfl
  · rw [e2, hR.regs]
  · rw [e3 _ rfl, ← hR.word_eq (l := .b i) hi rfl]; rfl

omit [Host] in
/-- No cell of the function but the callee's return address is in the stack below its frame. -/
theorem Ctx.Ok.off_stack (ho : Z.Ok) (hhi : Z.hi = Z.fb.toNat + Z.F) (h8 : 8 ≤ Z.F) {l : Loc} (hl : Z.OkR l 1) (n3 : l ≠ .f 0) (n4 : ∀ i < 8, l ≠ .f4 i) (n5 : ∀ i < 8, l ≠ .f1 i) {i : Nat} (hi : i < l.sz) :
    ¬(Z.lo ≤ (Z.addr l + BitVec.ofNat 64 i).toNat ∧ (Z.addr l + BitVec.ofNat 64 i).toNat < Z.fb.toNat + 8) := by
  have hwr := Ctx.wrap_of ho hl (by decide)
  rw [toNat_add_ofNat _ _ (by omega)]
  have hhw := ho.hw
  have hF := ho.h2F
  have fr : ∀ o, 8 ≤ o → o + l.sz ≤ Z.F → Z.addr l = Z.fb + BitVec.ofNat 64 o → ¬(Z.lo ≤ (Z.addr l).toNat + i ∧ (Z.addr l).toNat + i < Z.fb.toNat + 8) := fun o h1 h2 h3 ↦ by
    have : (Z.addr l).toNat = Z.fb.toNat + o := by rw [h3, toNat_add_ofNat _ _ (by omega)]
    omega
  have far : ∀ {a : BitVec 64} {n : Nat}, Z.Off a n → a.toNat ≤ (Z.addr l).toNat → (Z.addr l).toNat + l.sz ≤ a.toNat + n → ¬(Z.lo ≤ (Z.addr l).toNat + i ∧ (Z.addr l).toNat + i < Z.fb.toNat + 8) := fun {a n} h h1 h2 ↦ by
    unfold Ctx.Off at h; omega
  cases l with
  | v j =>
    have hl : j + 1 ≤ Z.N := hl
    have e : (Z.addr (.v j)).toNat = Z.v.toNat + 8 * j := toNat_add_ofNat _ _ (by have := ho.vw; unfold NoWrap at this; omega)
    exact far ho.sv (by omega) (by show _ + 8 ≤ _; omega)
  | b j =>
    have hl : j + 1 ≤ Z.NB := hl
    have e : (Z.addr (.b j)).toNat = Z.b.toNat + 8 * j := toNat_add_ofNat _ _ (by have := ho.bw; unfold NoWrap at this; omega)
    exact far ho.sb (by omega) (by show _ + 8 ≤ _; omega)
  | f o => exact fr o (by have : o ≠ 0 := fun h ↦ n3 (by rw [h]); have := hl.1; omega) (by have := hl.2.1; show o + 8 ≤ _; omega) rfl
  | f4 o => exact fr o (Nat.le_of_not_lt fun h ↦ n4 o h rfl) (by have h5 := hl.2.1; have := hl.2.2.1; show o + 4 ≤ _; omega) rfl
  | f1 o => exact fr o (Nat.le_of_not_lt fun h ↦ n5 o h rfl) (by have := hl.2; show o + 1 ≤ _; omega) rfl
  | k p => exact far (ho.sk p hl.2) (Nat.le_refl _) (Nat.le_refl _)
  | a => exact far (ho.sa hl.2) (Nat.le_refl _) (Nat.le_refl _)
  | g => exact far ho.sg (Nat.le_refl _) (Nat.le_refl _)

/-- The bytes that a callee may write, the function may. -/
theorem Body.sub (hb : Body rt S F Z R m) {x : Option (BitVec 64)} (p : BitVec 64) (h : ((Z.anc x).frame Z.fb 0 0 0 8).W p) : Z.W p := by
  have h1 := hb.base.ok.fhi
  have h2 := hb.F'
  refine h.imp id fun h ↦ h.imp id fun h ↦ ⟨h.1, ?_⟩
  have := h.2
  have : p.toNat < Z.fb.toNat + 8 := this
  omega

/-- **A call of another function over cells**: what its entry asks, and the function's state after its return. -/
theorem Body.call (hb : Body rt S F Z R m) (hR : Rel Z A m d) (hsp : A.r .rsp = Z.fb) (hg : A.M .g = (Kraken.label! "memcpy").toBitVec) {Sc : Nat} (hS : Sc + F ≤ S) (hF : F % 16 = 0) (x : Option (BitVec 64))
    (hx : ∀ a, x = some a → ∃ l, Z.OkR l 1 ∧ l.sz = 8 ∧ Z.addr l = a ∧ Z.fb.toNat + 8 ≤ a.toNat ∧ a.toNat + 8 ≤ R.toNat + 8 ∧ Apart Z.v (8 * Z.N) a 8 ∧ Apart Z.b (8 * Z.NB) a 8) :
    ∃ B, FnPre rt Sc ((Z.anc x).frame Z.fb 0 0 0 8) B d ∧ (∀ r, B.r r = A.r r) ∧ (∀ i < Z.N, B.M (.v i) = A.M (.v i)) ∧ (∀ i < Z.NB, B.M (.b i) = A.M (.b i)) ∧ (∀ p ∈ Z.P, B.M (.k p) = A.M (.k p)) ∧
      (∀ l, Z.OkR l 1 → l.sz = 8 → x = some (Z.addr l) → B.M .a = A.M l) ∧
      ∀ B' st', FnPost ((Z.anc x).frame Z.fb 0 0 0 8) B B' d st' → st'.pc = retOf d ∧ ∃ A', Rel Z A' m st'.data ∧ (∀ r, A'.r r = B'.r r) ∧ (∀ i < Z.N, A'.M (.v i) = B'.M (.v i)) ∧ (∀ i < Z.NB, A'.M (.b i) = B'.M (.b i)) ∧
        ∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → l ≠ .f 0 → (∀ i < 8, l ≠ .f4 i) → (∀ i < 8, l ≠ .f1 i) → A'.M l = A.M l := by
  have b := hb.base
  have ho := b.ok
  have hle := hb.le
  have hfb := hb.fb
  have h9 := hb.F'
  have hr := b.room
  have e : Z.fb.toNat = R.toNat - F := by rw [hfb, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := R.isLt; omega
  have hhi := b.hi
  have hhw := ho.hw
  have eo : ∀ (a : BitVec 64) (i : Nat), i < 8 → a.toNat + 8 ≤ 2 ^ 64 → (a + BitVec.ofNat 64 i).toNat = a.toNat + i := fun a i h1 h2 ↦ toNat_add_ofNat _ _ (by omega)
  have han : (Z.anc x).hasAn = true → ∃ a, x = some a ∧ (Z.anc x).an = a := fun h ↦ by cases x with | none => cases h | some a => exact ⟨a, rfl, rfl⟩
  have off : ∀ {a : BitVec 64} {n : Nat}, Z.Off a n → ((Z.anc x).frame Z.fb 0 0 0 8).Off a n := fun {a n} h ↦ h.imp id fun h ↦ by show Z.fb.toNat + 8 ≤ a.toNat; omega
  have hok : ((Z.anc x).frame Z.fb 0 0 0 8).Ok :=
    { vw := ho.vw, bw := ho.bw, vs := ho.vs, bs := ho.bs, kw := ho.kw, gw := ho.gw, vb := ho.vb, vk := ho.vk, bk := ho.bk, vg := ho.vg, bg := ho.bg
      aw := fun h ↦ by obtain ⟨a, h1, h2⟩ := han h; obtain ⟨_, -, -, -, h3, h4, -⟩ := hx a h1; show NoWrap (Z.anc x).an 8; rw [h2]; unfold NoWrap; omega
      hw := by show Z.fb.toNat + 8 ≤ 2 ^ 64; omega
      flo := by show Z.lo ≤ (Z.fb - 0#64).toNat; rw [BitVec.sub_zero]; exact ho.flo
      fhi := by show (Z.fb - 0#64).toNat + (0 + 8) ≤ Z.fb.toNat + 8; rw [BitVec.sub_zero]; omega
      h2F := Nat.zero_le _
      va := fun h ↦ by obtain ⟨a, h1, h2⟩ := han h; show Apart Z.v _ (Z.anc x).an 8; rw [h2]; exact (hx a h1).choose_spec.2.2.2.2.2.1
      ba := fun h ↦ by obtain ⟨a, h1, h2⟩ := han h; show Apart Z.b _ (Z.anc x).an 8; rw [h2]; exact (hx a h1).choose_spec.2.2.2.2.2.2
      sv := off ho.sv, sb := off ho.sb, sk := fun p hp ↦ off (ho.sk p hp), sg := off ho.sg
      sa := fun h ↦ by obtain ⟨a, h1, h2⟩ := han h; obtain ⟨_, -, -, -, h3, -⟩ := hx a h1; exact .inr (by show Z.fb.toNat + 8 ≤ (Z.anc x).an.toNat; rw [h2]; exact h3) }
  have fz : (Z.fb - 0#64) = Z.fb := BitVec.sub_zero _
  have stk : ∀ p : BitVec 64, Z.lo ≤ p.toNat → p.toNat < Z.hi → (d.dmem.get? p).isSome := fun p h1 h2 ↦ hR.kept p (b.stack p h1 h2)
  have f0 : ∀ i < 8, (d.dmem.get? (Z.fb + BitVec.ofNat 64 i)).isSome := fun i hi ↦ stk _ (by rw [eo _ i hi (by omega)]; omega) (by rw [eo _ i hi (by omega)]; omega)
  obtain ⟨B, q1, q2, q3, q4, q5, q6, q7, -⟩ := hR.enter (Z := (Z.anc x).frame Z.fb 0 0 0 8) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun h i hi ↦ by
      obtain ⟨a, h1, h2⟩ := han h
      obtain ⟨_, -, -, -, h3, h4, -⟩ := hx a h1
      show (d.dmem.get? ((Z.anc x).an + _)).isSome
      rw [h2]
      exact stk _ (by rw [eo _ i hi (by omega)]; omega) (by rw [eo _ i hi (by omega)]; omega)) (fun i hi ↦ by show (d.dmem.get? (Z.fb - 0#64 + _)).isSome; rw [fz]; exact f0 i hi) (Nat.zero_le _)
  have hrB : ∀ r, B.r r = A.r r := fun r ↦ (q2 r).trans (hR.regs r)
  have hsub := fun p ↦ hb.sub (x := x) p
  refine ⟨B, ⟨?_, q1, ?_, q6.trans hg⟩, hrB, q3, q4, q5, fun l hl h8 he ↦ ?_, fun B' st' hp ↦ ⟨hp.pc, ?_⟩⟩
  · rw [hrB, hsp]
    exact ⟨hok, rfl, by show Z.lo + Sc ≤ _; omega, fun p h1 h2 ↦ stk p h1 (by have : p.toNat < Z.fb.toNat + 8 := h2; omega), by have := b.align; omega,
      fun p y hy ↦ have := b.data p y hy; ⟨(hR.same p this.2).trans this.1, fun h ↦ this.2 (hsub p h)⟩, b.gotl⟩
  · rw [hrB, hsp]; rfl
  · rw [q7, ← hR.word_eq hl h8]; subst he; rfl
  · obtain ⟨A', w1, w2, w3, w4⟩ := hR.back hp.rel.df (fun p h ↦ hp.rel.same p fun h' ↦ h (hsub p h')) hp.rel.kept
    refine ⟨A', w1, fun r ↦ by rw [w2, hp.rel.regs], fun i hi ↦ ?_, fun i hi ↦ ?_, fun l hl n1 n2 n3 n4 n5 ↦ w4 l hl fun i hi ↦ hp.rel.same _ fun hW ↦ ?_⟩
    · rw [w3 (.v i) hi rfl, ← hp.rel.word_eq (l := .v i) hi rfl]; rfl
    · rw [w3 (.b i) hi rfl, ← hp.rel.word_eq (l := .b i) hi rfl]; rfl
    · rcases hW with h | h | h
      · have h := (inRange_iff ho.vw).mp h
        rw [toNat_add_ofNat _ _ (by have := Ctx.wrap_of ho hl (by decide); omega)] at h
        have := Ctx.apart_of (l' := .v 0) (c' := Z.N) ho hl (by show 0 + Z.N ≤ Z.N; omega) (by decide) (by omega) (.inr rfl) (by cases l <;> first | exact True.intro | exact absurd rfl (n1 _))
        have e0 : Z.addr (.v 0) = Z.v := BitVec.add_zero _
        rw [e0] at this
        rw [show Loc.sz (.v 0) = 8 from rfl] at this
        omega
      · have h := (inRange_iff ho.bw).mp h
        rw [toNat_add_ofNat _ _ (by have := Ctx.wrap_of ho hl (by decide); omega)] at h
        have := Ctx.apart_of (l' := .b 0) (c' := Z.NB) ho hl (by show 0 + Z.NB ≤ Z.NB; omega) (by decide) (by omega) (.inr rfl) (by cases l <;> first | exact True.intro | exact absurd rfl (n2 _))
        have e0 : Z.addr (.b 0) = Z.b := BitVec.add_zero _
        rw [e0] at this
        rw [show Loc.sz (.b 0) = 8 from rfl] at this
        omega
      · exact ho.off_stack (by omega) (by omega) hl n3 n4 n5 hi h

set_option maxHeartbeats 1000000 in
/-- **A copy of `n` words between the slice and the scratch.** -/
theorem Body.copy (hb : Body rt S F Z R m) {Sc : Nat} (hcp : MemcpySpec rt Sc) (hS : Sc + F ≤ S) (hF : F % 16 = 0) {st : MachineState} (hR : Rel Z A m st.data) (hsp : A.r .rsp = Z.fb) (hpc : st.pc = Kraken.label! "memcpy")
    {t s : Loc} {n : Nat} (ht : Z.OkR t n) (hs : Z.OkR s n) (hk : (∃ i j, t = .v i ∧ s = .b j) ∨ ∃ i j, t = .b i ∧ s = .v j) (hdi : A.r .rdi = Z.addr t) (hsi : A.r .rsi = Z.addr s) (hdx : A.r .rdx = BitVec.ofNat 64 (8 * n)) {Q : MachineState → Prop}
    (cont : ∀ A' st', Rel Z A' m st'.data → st'.pc = retOf st.data → A'.r .rsp = Z.fb + 8#64 → (∀ r, calleeSaved r = true → A'.r r = A.r r) → (∀ j < n, A'.M (t.add j) = A.M (s.add j)) →
      (∀ l, Z.OkR l 1 → (∀ j < n, t.add j ≠ l) → l ≠ .f 0 → (∀ i < 8, l ≠ .f4 i) → (∀ i < 8, l ≠ .f1 i) → A'.M l = A.M l) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have b := hb.base
  have ho := b.ok
  have hle := hb.le
  have hfb := hb.fb
  have h9 := hb.F'
  have hr := b.room
  have hhi := b.hi
  have hhw := ho.hw
  have hflo := ho.flo
  have e : Z.fb.toNat = R.toNat - F := by rw [hfb, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := R.isLt; omega
  have hvs := ho.vs; have hbs := ho.bs; have hv := ho.vw; have hbw := ho.bw; have hvb := ho.vb; have hsv := ho.sv; have hsb := ho.sb
  unfold NoWrap at hv hbw
  unfold Apart at hvb
  unfold Ctx.Off at hsv hsb
  -- where the two areas are, as numbers
  have area : ∀ l, Z.OkR l n → (∃ i, l = .v i) ∨ (∃ i, l = .b i) → (Z.addr l).toNat + 8 * n < 2 ^ 64 ∧ ((Z.addr l).toNat + 8 * n ≤ Z.lo ∨ Z.hi ≤ (Z.addr l).toNat) ∧ l.sz = 8 ∧ l.wr = true ∧
      (∀ p : BitVec 64, (Z.addr l).toNat ≤ p.toNat → p.toNat < (Z.addr l).toNat + 8 * n → Z.W p) := by
    rintro l hl (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hl : i + n ≤ Z.N := hl
      have e1 : (Z.addr (.v i)).toNat = Z.v.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
      refine ⟨by omega, by omega, rfl, rfl, fun p h1 h2 ↦ .inl ((inRange_iff ho.vw).mpr (by omega))⟩
    · have hl : i + n ≤ Z.NB := hl
      have e1 : (Z.addr (.b i)).toNat = Z.b.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
      refine ⟨by omega, by omega, rfl, rfl, fun p h1 h2 ↦ .inr (.inl ((inRange_iff ho.bw).mpr (by omega)))⟩
  have ta := area t ht (hk.imp (fun ⟨i, _, h, _⟩ ↦ ⟨i, h⟩) fun ⟨i, _, h, _⟩ ↦ ⟨i, h⟩)
  have sa := area s hs (hk.symm.imp (fun ⟨_, j, _, h⟩ ↦ ⟨j, h⟩) fun ⟨_, j, _, h⟩ ↦ ⟨j, h⟩)
  have hts : (Z.addr t).toNat + 8 * n ≤ (Z.addr s).toNat ∨ (Z.addr s).toNat + 8 * n ≤ (Z.addr t).toNat := by
    rcases hk with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
    all_goals
      have ht : i + n ≤ _ := ht
      have hs : j + n ≤ _ := hs
    · have e1 : (Z.addr (.v i)).toNat = Z.v.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
      have e2 : (Z.addr (.b j)).toNat = Z.b.toNat + 8 * j := toNat_add_ofNat _ _ (by omega)
      omega
    · have e1 : (Z.addr (.b i)).toNat = Z.b.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
      have e2 : (Z.addr (.v j)).toNat = Z.v.toNat + 8 * j := toNat_add_ofNat _ _ (by omega)
      omega
  have rn : reg st.data .rdx = BitVec.ofNat 64 (8 * n) := (hR.regs _).trans hdx
  have nn : (reg st.data .rdx).toNat = 8 * n := by rw [rn, BitVec.toNat_ofNat]; omega
  have rd : reg st.data .rdi = Z.addr t := (hR.regs _).trans hdi
  have rs : reg st.data .rsi = Z.addr s := (hR.regs _).trans hsi
  have rsp : rspOf st.data = Z.fb := (hR.regs _).trans hsp
  have mp : ∀ l, Z.OkR l n → l.sz = 8 → Mapped st.data.dmem (Z.addr l) (8 * n) := fun l hl h8 i hi ↦ by
    have h1 := hR.mem _ (Ctx.okR_add hl (show i / 8 < n by omega)) (i % 8) (by rw [show (l.add (i / 8)).sz = l.sz by cases l <;> rfl]; omega)
    rw [Ctx.addr_add hl (show i / 8 < n by omega), h8, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at h1
    rw [h1]; rfl
  have stk : ∀ k ≤ S - F, StackOk st.data k := fun k hk ↦ by
    refine ⟨by rw [rsp]; omega, by rw [rsp]; omega, fun i hi ↦ ?_⟩
    have e1 : (Z.fb - BitVec.ofNat 64 k).toNat = Z.fb.toNat - k := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have e2 : (Z.fb - BitVec.ofNat 64 k + BitVec.ofNat 64 i).toNat = Z.fb.toNat - k + i := by rw [toNat_add_ofNat _ _ (by omega), e1]
    rw [rsp]
    exact hR.kept _ (b.stack _ (by omega) (by omega))
  have scr : ∀ (k k' : Nat) (p : BitVec 64), k ≤ S - F → k' ≤ k + 8 → InRange (rspOf st.data - BitVec.ofNat 64 k) k' p → Z.lo ≤ p.toNat ∧ p.toNat < Z.fb.toNat + 8 := fun k k' p hk hk' h ↦ by
    have e1 : (Z.fb - BitVec.ofNat 64 k).toNat = Z.fb.toNat - k := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [rsp] at h
    have := (inRange_iff (by omega)).mp h
    omega
  have inT : ∀ p : BitVec 64, InRange (reg st.data .rdi) (reg st.data .rdx).toNat p → (Z.addr t).toNat ≤ p.toNat ∧ p.toNat < (Z.addr t).toNat + 8 * n := fun p h ↦ by
    rw [rd, nn] at h
    have := (inRange_iff (Nat.le_of_lt ta.1)).mp h
    omega
  have hpre : MemcpyPre st.data ∧ StackOk st.data Sc ∧ DataRule rt (CopyMem Sc st.data) st.data := by
    refine ⟨⟨stk 0 (Nat.zero_le _), by rw [rd, nn]; exact mp t ht ta.2.2.1, by rw [rs, nn]; exact mp s hs sa.2.2.1, by rw [rd, nn]; exact Nat.le_of_lt ta.1, by rw [rs, nn]; exact Nat.le_of_lt sa.1, by rw [rd, rs, nn]; exact hts, ?_⟩, stk Sc (by omega), ⟨⟨?_, hR.df⟩, fun p x hx ↦ ?_⟩⟩
    · rw [rd, nn, rsp]; unfold Apart; omega
    · rw [rsp]; have := b.align; omega
    · have := b.data p x hx
      refine ⟨(hR.same p this.2).trans this.1, fun h ↦ this.2 (h.elim (fun h ↦ ta.2.2.2.2 p (inT p h).1 (inT p h).2) (fun h ↦ ?_))⟩
      have := scr Sc _ p (by omega) (Nat.le_refl _) h
      exact .inr (.inr (by omega))
  obtain ⟨dd, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (hcp _ hpre) fun st' ⟨h1, h2, ⟨⟨d0, ⟨_, h4, h5, h6⟩, h7⟩, h8⟩, h9'⟩ ↦ ?_
  have hsame : ∀ p : BitVec 64, ¬((Z.addr t).toNat ≤ p.toNat ∧ p.toNat < (Z.addr t).toNat + 8 * n) → ¬(Z.lo ≤ p.toNat ∧ p.toNat < Z.fb.toNat + 8) → st'.data.dmem.get? p = dd.dmem.get? p := fun p n1 n2 ↦
    (h7 p fun h ↦ n2 (scr Sc _ p (by omega) (by omega) h)).trans (h5 p fun h ↦ n1 (inT p h))
  obtain ⟨A', w1, w2, w3, w4⟩ := hR.back (d' := st'.data) h9' (fun p hp ↦ hsame p (fun h ↦ hp (ta.2.2.2.2 p h.1 h.2)) fun h ↦ hp (.inr (.inr (by omega)))) h8
  refine cont A' st' w1 h1 ?_ (fun r hr ↦ ?_) (fun j hj ↦ ?_) fun l hl n1 n2 n3 n4 ↦ w4 l hl fun i hi ↦ hsame _ (fun h ↦ ?_) (ho.off_stack (by omega) (by omega) hl n2 n3 n4 hi)
  · rw [w2]; exact h2.trans (by rw [rsp])
  · rw [w2, ← hR.regs]; exact h6.1 r hr
  · have et := Ctx.okR_add ht hj
    have es := Ctx.okR_add hs hj
    have st8 : ∀ (l : Loc) (i : Nat), (l.add i).sz = l.sz := fun l i ↦ by cases l <;> rfl
    rw [w3 _ et (by rw [st8]; exact ta.2.2.1), ← hR.word_eq es (by rw [st8]; exact sa.2.2.1), Ctx.addr_add ht hj, Ctx.addr_add hs hj, ta.2.2.1, sa.2.2.1]
    refine word_copy (d := dd) (d' := st'.data) (n := n) (fun i hi ↦ ?_) hj
    have nn' : (reg dd .rdx).toNat = 8 * n := nn
    have hl : (_root_.NativeRustcX64.bytesOf dd.dmem (reg dd .rsi) (reg dd .rdx).toNat).length = 8 * n := by rw [nn']; simp [_root_.NativeRustcX64.bytesOf]
    have h10 := h4 i (by rw [hl]; exact hi)
    have e1 : (Z.addr t + BitVec.ofNat 64 i).toNat = (Z.addr t).toNat + i := toNat_add_ofNat _ _ (by omega)
    rw [show st'.data.dmem.get? (Z.addr t + BitVec.ofNat 64 i) = d0.get? (Z.addr t + BitVec.ofNat 64 i) from h7 _ fun h ↦ by have := scr Sc _ _ (by omega) (by omega) h; omega]
    have rd' : reg dd .rdi = Z.addr t := rd
    have rs' : reg dd .rsi = Z.addr s := rs
    rw [rd'] at h10
    refine h10.trans ?_
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (mp s hs sa.2.2.1 i hi)
    have hx : dd.dmem.get? (Z.addr s + BitVec.ofNat 64 i) = some x := hx
    rw [hx]
    simp only [_root_.NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, rs', hx]
    rfl
  · have := Ctx.apart_of (l' := t) (c' := n) ho hl ht (by decide) (Nat.pos_of_ne_zero fun h0 ↦ by omega) (.inr ta.2.2.2.1) (Loc.apart_of_not hl ht ta.2.2.2.1 n1)
    rw [toNat_add_ofNat _ _ (by have := Ctx.wrap_of ho hl (by decide); omega)] at h
    rw [ta.2.2.1] at this
    omega

end

#guard_axioms FnPre.body
#guard_axioms FnPre.ret
#guard_axioms Body.call
#guard_axioms Body.copy

end ProverAsm.Bus.X64.Sort.Cells
