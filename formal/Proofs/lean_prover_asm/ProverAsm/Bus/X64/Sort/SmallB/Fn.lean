module

public import ProverAsm.Bus.X64.Sort.SmallB.Heads
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`: its contract, its entry, its epilogue, and at most 32 words

`QArgs`: what a caller gives: `n` words of the slice from `lo`, a stable list; the whole scratch; the limit; no ancestor's pivot, or one whose key is at most each key of the words. `QsAt rt S N L`: with `S` bytes of stack, at most `N` words and a limit of at most `L`,
it returns with the words sorted (`Sd`). `qs_small`: this for `N = 32`, where the code goes to the small sort at once.
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The context with its four-byte cell at `q`. -/
def Ctx.requ (Z : Ctx) (q : Nat) : Ctx := { Z with q := q }

end

public section

variable [Host] {rt : Runtime} {S F : Nat} {Z : Ctx} {A : Abs} {m d : MachineData} {R : BitVec 64}

theorem Body.requ (hb : Body rt S F Z R m) (q : Nat) : Body rt S F (Z.requ q) R m :=
  ⟨⟨⟨hb.base.ok.vw, hb.base.ok.bw, hb.base.ok.vs, hb.base.ok.bs, hb.base.ok.kw, hb.base.ok.aw, hb.base.ok.gw, hb.base.ok.hw, hb.base.ok.flo, hb.base.ok.fhi, hb.base.ok.h2F, hb.base.ok.vb, hb.base.ok.vk, hb.base.ok.bk, hb.base.ok.va, hb.base.ok.ba, hb.base.ok.vg, hb.base.ok.bg,
    hb.base.ok.sv, hb.base.ok.sb, hb.base.ok.sk, hb.base.ok.sa, hb.base.ok.sg⟩, hb.base.hi, hb.base.room, hb.base.stack, hb.base.align, hb.base.data, hb.base.gotl⟩, hb.fb, hb.F', hb.le, hb.eight⟩

/-- **Another view of the frame**: its words as before, the four-byte cell somewhere else. -/
theorem Rel.requ (hb : Body rt S F Z R m) (hR : Rel Z A m d) (q : Nat) : ∃ B, Rel (Z.requ q) B m d ∧ (∀ r, B.r r = A.r r) ∧ ∀ l, l.sz = 8 → Z.OkR l 1 → B.M l = A.M l := by
  have ho := hb.base.ok
  have h1 := ho.flo; have h2 := ho.fhi; have h3 := ho.hw; have h4 := ho.h2F
  have fr : ∀ o i, o + i < Z.F → (d.dmem.get? (Z.fb + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome := fun o i h ↦ by
    have e : (Z.fb + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = Z.fb.toNat + (o + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    exact hR.kept _ (hb.base.stack _ (by omega) (by omega))
  obtain ⟨B, e1, e2, e3⟩ := Rel.make (Y := Z.requ q) (m0 := m) (d := d) hR.df hR.same hR.kept fun l hl i hi ↦ by
    have sm : Z.OkR l 1 → (d.dmem.get? ((Z.requ q).addr l + BitVec.ofNat 64 i)).isSome := fun h ↦ by
      rw [show (Z.requ q).addr l = Z.addr l by cases l <;> rfl, hR.mem l h i hi]; rfl
    cases l with
    | v j => exact sm hl
    | b j => exact sm hl
    | k p => exact sm hl
    | g => exact sm hl
    | a => exact sm hl
    | f o => exact fr o i (by have h := hl.2.1; have : i < 8 := hi; have h : o + 8 * 1 ≤ Z.F := h; omega)
    | f4 o => exact fr o i (by obtain ⟨-, h5, h6, -⟩ := hl; have : i < 4 := hi; have h5 : o = q := h5; have h6 : q + 4 ≤ Z.F := h6; omega)
    | f1 o => exact sm hl
  refine ⟨B, e1, fun r ↦ (e2 r).trans (hR.regs r), fun l h8 hl ↦ ?_⟩
  rw [e3 l h8, show (Z.requ q).addr l = Z.addr l by cases l <;> rfl, hR.word_eq hl h8]

end

end ProverAsm.Bus.X64.Sort.Cells

namespace ProverAsm.Bus.X64.Sort.SmallB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

@[expose] public section

/-- The label of `quicksort<&LeafBlock>`. -/
def qsLabel : Kraken.Label := "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable9quicksort9quicksortRNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf9LeafBlockNCINvMNtCsgFX3jaOk65H_5alloc5sliceSB15_11sort_by_keyjNCNCNvB18_12build_leavess3_0s_0E0EB1a_"

/-- **`quicksort`'s arguments**, but the ancestor's pivot. -/
structure QArg (Y : Ctx) (K : BitVec 64 → BitVec 64) (A : Abs) (lo n N L : Nat) : Prop where
  hn : n ≤ N
  hN : n ≤ 256
  hv : lo + n ≤ Y.N
  hb : n + 16 ≤ Y.NB
  hP : ∀ i < n, A.M (.v (lo + i)) ∈ Y.P
  hK : ∀ p ∈ Y.P, A.M (.k p) = K p
  hst : Stb K (seg A.M .v lo n)
  rdi : A.r .rdi = Y.v + BitVec.ofNat 64 (8 * lo)
  rsi : A.r .rsi = BitVec.ofNat 64 n
  rdx : A.r .rdx = Y.b
  rcx : A.r .rcx = BitVec.ofNat 64 Y.NB
  lim : ∃ e ≤ L, uop .trunc .W32 (A.r .r8) = BitVec.ofNat 64 e

/-- **`quicksort`'s arguments.** -/
structure QArgs (Y : Ctx) (K : BitVec 64 → BitVec 64) (A : Abs) (lo n N L : Nat) : Prop extends QArg Y K A lo n N L where
  anc : A.r .r9 = 0#64 ∨ Y.hasAn = true ∧ A.r .r9 = Y.an ∧ A.r .r9 ≠ 0#64 ∧ A.M .a ∈ Y.P ∧ ∀ i < n, (K (A.M .a)).toNat ≤ (K (A.M (.v (lo + i)))).toNat

/-- **The words sorted** in the slice, the rest of the slice as before. -/
structure Sd (Y : Ctx) (K : BitVec 64 → BitVec 64) (A A' : Abs) (lo n : Nat) : Prop where
  srt : Srt K (seg A'.M .v lo n)
  perm : (seg A'.M .v lo n).Perm (seg A.M .v lo n)
  out : ∀ i < Y.N, i < lo ∨ lo + n ≤ i → A'.M (.v i) = A.M (.v i)

/-- **`quicksort` sorts** at most `N` words, with a limit of at most `L` and `S` bytes of stack. -/
def QsAt [Host] (rt : Runtime) (S N L : Nat) : Prop :=
  ∀ (Y : Ctx) (A : Abs) (K : BitVec 64 → BitVec 64) (lo n : Nat) (st : MachineState) (Q : MachineState → Prop), FnPre rt S Y A st.data → QArgs Y K A lo n N L → st.pc = Kraken.label! qsLabel →
    (∀ A' st', FnPost Y A A' st.data st' → Sd Y K A A' lo n → Eventually (step1 Host.exe) Q st') → Eventually (step1 Host.exe) Q st

def rsEn : List Rg := [{ c := 13, al := [((.reg .rsp), 96), ((.bin .sub .W64 (.reg .rsp) (.lit 8)), 88), ((.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)), 80), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)), 72), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 64), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 56), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 48), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 40)), 8)] }]
def rsEp : List Rg := [{ c := 13, al := [(.reg .rsp, 8), ((.bin .add .W64 (.lit 40) (.reg .rsp)), 48), ((.bin .add .W64 (.bin .add .W64 (.lit 40) (.reg .rsp)) (.lit 8)), 56), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 40) (.reg .rsp)) (.lit 8)) (.lit 8)), 64), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 40) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)), 72), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 40) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 80), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 40) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 88), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 40) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 96)] }]

end

public section

sym_walk wEn := run code jumpTargets [17, 42] 0 (S0 rsEn)
sym_walk wEp := run code jumpTargets [] 689 (S0 rsEp)

variable [Host] {rt : Runtime} {k k8 S : Nat} {Y : Ctx} {A B : Abs} {m : MachineData} {lo n N L : Nat} {K : BitVec 64 → BitVec 64} {Q : MachineState → Prop}

/-- `quicksort`'s own context. -/
@[expose] def qY (Y : Ctx) (A : Abs) (q : Nat) : Ctx := Y.frame (A.r .rsp) 96 0 0 q

/-- **The function's own state after its entry**: the caller's registers in the frame, the slice, the scratch and the keys as they were. -/
structure Own (Y : Ctx) (A B : Abs) : Prop where
  rsp : B.r .rsp = A.r .rsp - 88#64
  saved : B.M (.f 88) = A.r .rbp ∧ B.M (.f 80) = A.r .r15 ∧ B.M (.f 72) = A.r .r14 ∧ B.M (.f 64) = A.r .r13 ∧ B.M (.f 56) = A.r .r12 ∧ B.M (.f 48) = A.r .rbx
  g : B.M .g = (Kraken.label! "memcpy").toBitVec
  k : ∀ p ∈ Y.P, B.M (.k p) = A.M (.k p)

/-- What is so at the loop (directive 42) and at the small sort (17) after the entry. -/
structure Entered (Y : Ctx) (A B : Abs) (m : MachineData) : Prop extends Own Y A B where
  v : ∀ i < Y.N, B.M (.v i) = A.M (.v i)
  a : Y.hasAn = true → B.M .a = A.M .a
  ret : Int64.ofBitVec (B.M (.f 96)) = retOf m
  f8 : B.M (.f 8) = A.r .rcx
  f24 : B.M (.f 24) = A.r .r9
  rbx : B.r .rbx = A.r .rdx
  r14 : B.r .r14 = A.r .rsi

/-- **The entry** (directives 0 to 17 or 42). -/
theorem enter (hp : Placed code k) {st : MachineState} (h : FnPre rt S Y A st.data) (hS : 96 ≤ S) (hn : A.r .rsi = BitVec.ofNat 64 n) (hN : n < 2 ^ 64) (hpc : st.pc = Kraken.label! qsLabel)
    (cont : ∀ B st', Body rt S 96 (qY Y A 104) (A.r .rsp) st.data → Rel (qY Y A 104) B st.data st'.data → Entered Y A B st.data → (n ≤ 32 ∧ st'.pc = Host.addrOf (k + 17) ∧ B.r .r15 = A.r .rdi ∨
      32 < n ∧ st'.pc = Host.addrOf (k + 42) ∧ B.r .r12 = A.r .rdi ∧ B.r .rbp = uop .trunc .W32 (A.r .r8)) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hl : Kraken.label! qsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  obtain ⟨hb, B, hR, br, bv, bb, bk, bg, ba, bret⟩ := h.body (F := 96) (h1 := 0) (h2 := 0) (q := 104) hS (by decide) (by decide)
  have hY := hb.base.ok
  have efb : (Y.frame (A.r .rsp) 96 0 0 104).fb = A.r .rsp - 96#64 := rfl
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.f 0]) hp wEn (by decide +kernel) hY rfl (hR.ret _) (hpc.trans hl) ?_ ?_ ?_ ?_
  · simp only [rsEn, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and]; exact ⟨⟨by decide, .inr trivial⟩, by show 0 + 8 * 13 ≤ 96 + 8; omega, .inr (Nat.le_refl _), .inl (by show 0 + 8 * 13 ≤ 104; omega)⟩
  · simp [rsEn, ApAll, ApOne]
  · simp only [rsEn, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, efb, br]
    all_goals adz
  · refine ⟨?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, br, hn, BitVec.toNat_ofNat] at hc2
      generalize hC : Cells.next _ _ _ = C at hR2
      have cM : ∀ l, (∀ o < 96, l ≠ .f o) → C.M l = B.M l := fun l hl ↦ by rw [← hC]; states; cells [Abs.ret, Nat.reduceMul, hl, Nat.reduceLT]
      have g : Entered Y A C st.data := by
        refine ⟨⟨?_, ?_, ?_, fun p hp ↦ (cM _ (by simp)).trans (bk p hp)⟩, fun i hi ↦ (cM _ (by simp)).trans (bv i hi), fun h ↦ (cM _ (by simp)).trans (ba h), ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hC]; states; cells [Abs.ret, br]; adi
        · rw [← hC]; states; cells [Abs.ret, br, Nat.reduceMul, Nat.reduceEqDiff, and_self]
        · exact (cM _ (by simp)).trans (bg.trans h.got)
        · rw [cM _ (by simp only [ne_eq, Loc.f.injEq]; omega)]; exact bret
        all_goals rw [← hC]; states; cells [Abs.ret, br, Nat.reduceMul, Nat.reduceEqDiff]
      refine cont C st' hb hR2 g ?_
    · exact .inr ⟨by omega, hs2, by rw [← hC]; states; cells [Abs.ret, br], by rw [← hC]; states; cells [Abs.ret, br]⟩
    · exact .inl ⟨by omega, hs2, by rw [← hC]; states; cells [Abs.ret, br]⟩

/-- **The epilogue** (directive 689 to the return). -/
theorem leave (hp : Placed code k) {st0 : MachineState} (h : FnPre rt S Y A st0.data) (hb : Body rt S 96 (qY Y A 104) (A.r .rsp) st0.data) (o : Own Y A B) (hret : Int64.ofBitVec (B.M (.f 96)) = retOf st0.data) {st : MachineState} (hR : Rel (qY Y A 104) B st0.data st.data)
    (hpc : st.pc = Host.addrOf (k + 689)) (cont : ∀ A' st', FnPost Y A A' st0.data st' → (∀ i < Y.N, A'.M (.v i) = B.M (.v i)) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hY := hb.base.ok
  have efb : (qY Y A 104).fb = A.r .rsp - 96#64 := rfl
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.f 0]) hp wEp (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsEp, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and]; exact ⟨⟨by decide, .inr trivial⟩, by show 0 + 8 * 13 ≤ 96 + 8; omega, .inr (Nat.le_refl _), .inl (by show 0 + 8 * 13 ≤ 104; omega)⟩
  · simp [rsEp, ApAll, ApOne]
  · simp only [rsEp, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, efb, o.rsp]
    all_goals (try rw [BitVec.add_comm 40#64]); adi
  · refine ⟨fun st' hR2 _ hs2 ↦ ?_, trivial⟩
    generalize hC : Cells.next _ _ _ = C at hR2
    cells [Abs.ret, Nat.reduceMul] at hs2
    have cM : ∀ l, C.M l = B.M l := fun l ↦ by rw [← hC]; states; cells [Abs.ret]
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := o.saved
    obtain ⟨A', p1, p2, -, -⟩ := h.ret (F := 96) (h1 := 0) (h2 := 0) (q := 104) hR2 (hs2.trans hret) (by rw [← hC]; states; cells [Abs.ret, o.rsp]; rw [BitVec.add_comm 40#64]; adi) fun r hr ↦ by
      cases r <;> first | cases hr | skip
      all_goals rw [← hC]; states; cells [Abs.ret, Nat.reduceMul]
      all_goals assumption
    exact cont A' st' p1 fun i hi ↦ (p2 i hi).trans (cM _)

/-- **At most 32 words**: whatever the limit. -/
theorem qs_small (hp : Placed code k) (hp8 : Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure02.code k8) (hS : 168 ≤ S) : QsAt rt S 32 L := by
  intro Y A K lo n st Q h a hpc cont
  refine enter hp h (by omega) a.rsi (by have := a.hN; omega) hpc fun B st1 hb hR e hw ↦ ?_
  have hsp : B.r .rsp = (qY Y A 104).fb + 8#64 := by rw [e.rsp]; show _ = A.r .rsp - 96#64 + 8#64; adi
  rcases hw with ⟨hn, hpc1, h15⟩ | ⟨hn, -⟩
  · have es : seg B.M .v lo n = seg A.M .v lo n := seg_congr fun i hi ↦ e.v _ (by have := a.hv; omega)
    have c : SmallPre (qY Y A 104) K B lo n := ⟨hn, a.hv, a.hb, fun i hi ↦ by rw [e.v _ (by have := a.hv; omega)]; exact a.hP i hi, fun p hp ↦ (e.k p hp).trans (a.hK p hp), by rw [es]; exact a.hst, hsp, h15.trans a.rdi, e.r14.trans a.rsi, e.rbx.trans a.rdx, e.g⟩
    refine small_sorted hp hp8 hb hS rfl (Nat.le_refl _) c hR hpc1 fun D st2 hR2 hpc2 g ↦ ?_
    have gf : ∀ o, 48 ≤ o → o ≤ 96 → o % 8 = 0 → D.M (.f o) = B.M (.f o) := fun o h1 h2 h3 ↦ g.others _ ⟨h3, by show o + 8 * 1 ≤ 96 + 8; omega, .inr (Nat.zero_le _), .inl (by show o + 8 * 1 ≤ 104; omega)⟩ (by simp) (by simp) (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp)
    refine leave hp h hb ⟨g.rsp.trans e.rsp, ?_, (g.others .g rfl (by simp) (by simp) (by simp) (by simp)).trans e.g, fun p hp ↦ (g.others (.k p) ⟨rfl, hp⟩ (by simp) (by simp) (by simp) (by simp)).trans (e.k p hp)⟩ (by rw [gf 96 (by decide) (by decide) rfl]; exact e.ret) hR2 hpc2 fun A' st3 p p1 ↦ ?_
    · rw [gf 88 (by decide) (by decide) rfl, gf 80 (by decide) (by decide) rfl, gf 72 (by decide) (by decide) rfl, gf 64 (by decide) (by decide) rfl, gf 56 (by decide) (by decide) rfl, gf 48 (by decide) (by decide) rfl]; exact e.saved
    · have ed : seg A'.M .v lo n = seg D.M .v lo n := seg_congr fun i hi ↦ p1 _ (by have := a.hv; omega)
      refine cont A' st3 p ⟨by rw [ed]; exact g.srt, by rw [ed, ← es]; exact g.perm, fun i hi h1 ↦ ?_⟩
      rw [p1 i hi, g.others (.v i) hi (fun t ht ↦ by simp only [ne_eq, Loc.v.injEq]; omega) (by simp) (by simp) (by simp), e.v i hi]
  · have := a.hn; omega

set_option maxHeartbeats 1000000 in
/-- **A call of `quicksort`**, `x` the address of the ancestor's pivot, if any. -/
theorem callQ {F Sc : Nat} {Z : Ctx} {R : BitVec 64} (hq : QsAt rt Sc N L) (hb : Body rt S F Z R m) (hS : Sc + F ≤ S) (hF : F % 16 = 0) (h8 : 8 ≤ Z.q) (h1 : 8 ≤ Z.h1 ∨ Z.h2 = 0) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Kraken.label! qsLabel)
    (hsp : B.r .rsp = Z.fb) (hg : B.M .g = (Kraken.label! "memcpy").toBitVec) (a : QArg Z K B lo n N L) (x : Option (BitVec 64))
    (hx : ∀ a, x = some a → ∃ l, Z.OkR l 1 ∧ l.sz = 8 ∧ Z.addr l = a ∧ Z.fb.toNat + 8 ≤ a.toNat ∧ a.toNat + 8 ≤ R.toNat + 8 ∧ Apart Z.v (8 * Z.N) a 8 ∧ Apart Z.b (8 * Z.NB) a 8)
    (ha : B.r .r9 = 0#64 ∨ ∃ l, x = some (Z.addr l) ∧ Z.OkR l 1 ∧ l.sz = 8 ∧ B.r .r9 = Z.addr l ∧ Z.addr l ≠ 0#64 ∧ B.M l ∈ Z.P ∧ ∀ i < n, (K (B.M l)).toNat ≤ (K (B.M (.v (lo + i)))).toNat)
    (cont : ∀ D st', Rel Z D m st'.data → st'.pc = retOf st.data → D.r .rsp = Z.fb + 8#64 → (∀ r, calleeSaved r = true → D.r r = B.r r) → Sd Z K B D lo n → (∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → l ≠ .f 0 → D.M l = B.M l) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨C, h1', h2, h3, h4, h5, h5a, h6⟩ := hb.call hR hsp hg (Sc := Sc) hS hF x hx
  have hv := a.hv
  have cs : seg C.M .v lo n = seg B.M .v lo n := seg_congr fun i hi ↦ h3 _ (by omega)
  have cv : ∀ i < n, C.M (.v (lo + i)) = B.M (.v (lo + i)) := fun i hi ↦ h3 _ (by omega)
  refine hq _ C K lo n st Q h1' ⟨⟨a.hn, a.hN, a.hv, a.hb, fun i hi ↦ by rw [cv i hi]; exact a.hP i hi, fun p hp ↦ (h5 p hp).trans (a.hK p hp), by rw [cs]; exact a.hst, (h2 _).trans a.rdi, (h2 _).trans a.rsi, (h2 _).trans a.rdx, (h2 _).trans a.rcx, by rw [h2]; exact a.lim⟩, ?_⟩ hpc fun A' st' p sd ↦ ?_
  · rcases ha with ha | ⟨l, e1, e2, e3, e4, e5, e6, e7⟩
    · exact .inl ((h2 _).trans ha)
    · subst e1
      have ea := h5a l e2 e3 rfl
      exact .inr ⟨rfl, (h2 _).trans e4, by rw [h2, e4]; exact e5, by rw [ea]; exact e6, fun i hi ↦ by rw [ea, cv i hi]; exact e7 i hi⟩
  · obtain ⟨q1, D, q2, q3, q4, q5, q6⟩ := h6 A' st' p
    have ds : seg D.M .v lo n = seg A'.M .v lo n := seg_congr fun i hi ↦ q4 _ (by omega)
    refine cont D st' q2 q1 (by rw [q3, p.rsp, h2, hsp]) (fun r hr ↦ by rw [q3, p.saved r hr, h2]) ⟨by rw [ds]; exact sd.srt, by rw [ds, ← cs]; exact sd.perm, fun i hi h ↦ by rw [q4 i hi, sd.out i hi h, h3 i hi]⟩ fun l hl n1 n2 n3 ↦ q6 l hl n1 n2 n3 (fun i hi he ↦ ?_) fun i hi he ↦ ?_
    · subst he; have := hl.2.1; omega
    · subst he; have h9 := hl.1; have h10 := hl.2; omega

end

#guard_axioms qs_small
#guard_axioms callQ

end ProverAsm.Bus.X64.Sort.SmallB
