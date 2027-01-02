module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Slots
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.TagWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.TagWalks
import ProverAsm.Bus.X64.Table.Prove.Own
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Job
import ProverAsm.Bus.X64.Table.Prove.Join
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The fold of a large table: the slots are marked empty (4160 to 4201)

- `Tagged j`: the first `j` slots have the tag `0`. `tag_one`, `tag_four`: the two loops, which mark one slot a turn, and four.
- `slots_empty`: all slots are marked.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The first `j` slots are marked empty.** -/
structure Tagged [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8)
    (pv : VecHdr) (j : Nat) (m : MachineData) : Prop where
  st : Slotted c r i X v q σ' lines P d rk sp bytes pv m
  tags : ∀ w < j, m.dmem.get? (off q (slotBytes * w)) = some 0

end

public section

section
variable [Host] {c : TCall} {k r i j : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {m m' : MachineData}

/-- The address of a slot, and its place in the block. -/
theorem Slotted.addr (h : Slotted c r i X v q σ' lines P d rk sp bytes pv m) {o : Nat} (ho : o < slotBytes * c.T) : (off q o).toNat = q.toNat + o ∧ InRange (slotsOf c q).1 (slotsOf c q).2 (off q o) := by
  have hw := (own_live h.kept (.head _)).2.1
  unfold NoWrap at hw
  simp only at hw
  exact ⟨toNat_add_ofNat _ _ (by omega), inRange_lt' ho⟩

/-- No other held block has a byte of the slots. -/
theorem Slotted.others (h : Slotted c r i X v q σ' lines P d rk sp bytes pv m) {b : BitVec 64 × Nat} (hb : b ∈ P.blocks c.a.n ++ pv.block 1) {x : BitVec 64} (hx : InRange b.1 b.2 x) :
    ¬ InRange (slotsOf c q).1 (slotsOf c q).2 x := fun hy ↦ (List.nodup_cons.mp (own_nodup h.kept)).1 (own_eq h.kept (.tail _ hb) (.head _) hx hy ▸ hb)

/-- **A step that leaves the other held blocks**, and the words of the frame that the fold reads later. -/
theorem Slotted.move {L : List (Nat × Nat)} (he : Entry c) (H : HomeC c) (h : Slotted c r i X v q σ' lines P d rk sp bytes pv m) (k1 : KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) m')
    (s : Stay c L (P.blocks c.a.n ++ pv.block 1) m m') (h15 : reg m' .r15 = recOf P i) (h12 : reg m' .r12 = off P.tables (tableBytes * 6)) (h13 : reg m' .r13 = BitVec.ofNat 64 (tasksN c r)) (h14 : reg m' .r14 = q)
    (hc : ((heldClear L && clearAll L jobOs && clearAll L laneOs && clear L 1016 1) && clearAll L (endOs ++ [192, 1120, 480, 384])) = true := by decide) : Slotted c r i X v q σ' lines P d rk sp bytes pv m' := by
  rw [Bool.and_eq_true] at hc
  obtain ⟨p, e, a1, a2, a3⟩ := h.two
  have w := fun {o n : Nat} (ho : o ∈ endOs ++ [192, 1120, 480, 384]) (hw : FW c m o n) ↦ s.word hc.2 ho hw
  exact ⟨h.at_.stay he H s (k1.sub (fun _ hb ↦ .tail _ hb) (List.nodup_cons.mp (own_nodup h.kept)).2) hc.1, allOf_mk fun p hp ↦ w (List.mem_append_left _ (List.mem_map_of_mem (f := (·.1)) hp)) (mem_of_allOf h.ends hp), k1, h.align, h15, h12, h13, h14,
    ⟨w (by decide) h.count.1, w (by decide) h.count.2⟩, p, e, a1, w (by decide) a2, w (by decide) a3⟩

/-- **A step that writes slots alone.** -/
theorem Slotted.step (he : Entry c) (H : HomeC c) (h : Slotted c r i X v q σ' lines P d rk sp bytes pv m) (k1 : KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) m') (hb : reg m' .rbp = reg m .rbp)
    (hf : FrSame c.m0 [] m.dmem m'.dmem) {V : BitVec 64 → Prop} (hs : ∀ x, ¬ scratchRet c.m0 c.S x → ¬ V x → m'.dmem.get? x = m.dmem.get? x) (hV : ∀ x, V x → InRange (slotsOf c q).1 (slotsOf c q).2 x)
    (h15 : reg m' .r15 = recOf P i) (h12 : reg m' .r12 = off P.tables (tableBytes * 6)) (h13 : reg m' .r13 = BitVec.ofNat 64 (tasksN c r)) (h14 : reg m' .r14 = q) : Slotted c r i X v q σ' lines P d rk sp bytes pv m' :=
  h.move he H k1 (stay_own H h.kept hb hf hs (fun x hx ↦ ⟨_, .head _, hV x hx⟩) fun _ hb ↦ ⟨.tail _ hb, fun x hx hy ↦ h.others hb hx (hV x hy)⟩) h15 h12 h13 h14

/-- A step that writes the stack alone. -/
theorem Tagged.still {L : List (Nat × Nat)} (he : Entry c) (H : HomeC c) (h : Tagged c r i X v q σ' lines P d rk sp bytes pv j m) (hj : j ≤ c.T) (k1 : KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) m')
    (s : Stay c L (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) m m') (h15 : reg m' .r15 = recOf P i) (h12 : reg m' .r12 = off P.tables (tableBytes * 6)) (h13 : reg m' .r13 = BitVec.ofNat 64 (tasksN c r)) (h14 : reg m' .r14 = q)
    (hc : ((heldClear L && clearAll L jobOs && clearAll L laneOs && clear L 1016 1) && clearAll L (endOs ++ [192, 1120, 480, 384])) = true := by decide) : Tagged c r i X v q σ' lines P d rk sp bytes pv j m' :=
  ⟨h.st.move he H k1 (s.sub fun _ hb ↦ .tail _ hb) h15 h12 h13 h14 hc, fun w hw ↦ (s.blocks _ (.head _) _ (h.st.addr (by unfold slotBytes; omega)).2).trans (h.tags w hw)⟩

/-- The goal of the loops. -/
abbrev AllEmpty (c : TCall) (k r i : Nat) (X : State) (v : BitVec 64 × Nat) (q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) :
    MachineState → Prop := At k 4201 (Tagged c r i X v q σ' lines P d rk sp bytes pv c.T)

/-- **A turn of the loop that marks one slot.** `a` slots were marked before the loop, and `n` are left then. -/
theorem tag_one (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {a n : Nat} (hT : c.T < 2 ^ 52) (ha : a + n = c.T) : ∀ e j, j + e = n → 0 < e →
    Stretch k 4196 (fun m ↦ Tagged c r i X v q σ' lines P d rk sp bytes pv (a + j) m ∧ reg m .rax = BitVec.ofNat 64 (slotBytes * n) ∧ reg m .rcx = off q (slotBytes * a) ∧ reg m .rdx = BitVec.ofNat 64 (slotBytes * j))
      (AllEmpty c k r i X v q σ' lines P d rk sp bytes pv)
  | 0, _, _, h0 => absurd h0 (Nat.lt_irrefl _)
  | e + 1, j, hj, _ => by
    rintro m ⟨h, hax, hcx, hdx⟩
    have H : HomeC c := he.home hS
    have hsl := h.st.addr (o := slotBytes * (a + j)) (by unfold slotBytes; omega)
    have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
    let p := off q (slotBytes * (a + j))
    let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 (tasksN c r), q, BitVec.ofNat 64 (slotBytes * n), off q (slotBytes * a), BitVec.ofNat 64 (slotBytes * j), p]
    have hrs : tag1T.regions (gh c vs) = frameReg c.m0 :: [(p, 1)] := rfl
    have hpb : ∀ x, InRange p 1 x → x = p := fun x hx ↦ by
      have e1 := (eq_add_off (a := p) (q := x)).symm
      have h0 : (x - p).toNat = 0 := by have : (x - p).toNat < 1 := hx; omega
      rwa [h0, z0] at e1
    have hseen : Seen c.S c.m0 m.dmem (p, 1) := (own_seen H h.st.kept (.head _)).part (o := slotBytes * (a + j)) (k := 1) (by simp only; unfold slotBytes; omega) Nat.one_pos
    have fin : ∀ (lf : Leaf) (st1 : MachineState), lf.Holds (tag1T.envAt k (gh c vs) m) k st1 → (lf.S.reg .r15 = some (.var 19) ∧ lf.S.reg .r12 = some (.var 20) ∧ lf.S.reg .r13 = some (.var 21) ∧ lf.S.reg .r14 = some (.var 22)) →
        ProverX64V3Clmul.Runtime.wroteAt 1 0 1 (.lit 0) lf.S.mem = true → KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) st1.data → reg st1.data .rbp = reg m .rbp → FrSame c.m0 [] m.dmem st1.data.dmem →
        (∀ x, ¬ scratchRet c.m0 c.S x → ¬ x = p → st1.data.dmem.get? x = m.dmem.get? x) → Tagged c r i X v q σ' lines P d rk sp bytes pv (a + (j + 1)) st1.data := by
      intro lf st1 hl ⟨a1, a2, a3, a4⟩ hw k1 hb hf hs
      refine ⟨h.st.step he H k1 hb hf hs (fun x hx ↦ hx ▸ hsl.2) (hl.1.regs _ (.var 19) a1) (hl.1.regs _ (.var 20) a2) (hl.1.regs _ (.var 21) a3) (hl.1.regs _ (.var 22) a4), fun w hw' ↦ ?_⟩
      by_cases e1 : w = a + j
      · subst e1
        have h1 := hl.1.bytesAt_write (b := p) (n := 1) rfl (Nat.le_refl 1) (ProverX64V3Clmul.Runtime.wroteAt_get hw) 0 (by rw [List.length_map, List.length_range]; exact Nat.one_pos)
        rw [z0, z0] at h1
        rw [show off q (slotBytes * (a + j)) = p from rfl, h1, List.getElem_map, List.getElem_range]
        exact congrArg some (show Sym.byteOf 0#64 0 = (0 : UInt8) by decide)
      · have hsw := h.st.addr (o := slotBytes * w) (by unfold slotBytes; omega)
        refine (hs _ (own_seen H h.st.kept (.head _) |>.stack _ hsw.2) fun e2 ↦ e1 ?_).trans (h.tags w (by omega))
        have := congrArg BitVec.toNat e2
        rw [hsw.1, hsl.1] at this
        unfold slotBytes at this
        omega
    refine own_walk (A := tag1T) (st := ⟨m, _⟩) (1, 1) (by decide) H h.st.kept h.st.at_.held.rounds.body.rbp hp wTag1 hrs ⟨hseen, trivial⟩ ⟨trivial, trivial⟩ (V := fun x ↦ x = p)
      (fun b n hb ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (p, 1) = some (b, n) from hb)); exact ⟨Nat.le_refl _, fun x hx ↦ ⟨⟨_, .head _, hpb x hx ▸ hsl.2⟩, hpb x hx⟩⟩) rfl rfl
      ⟨h.st.r15, h.st.r12, h.st.r13, h.st.r14, hax, hcx, hdx, trivial⟩ trivial trivial ⟨?_, trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl hr1 k1 hb hf hs ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl hr1 k1 hb hf hs ↦ ?_⟩, trivial⟩
    · show BinOp.add.apply .W64 (off q (slotBytes * a)) (BitVec.ofNat 64 (slotBytes * j)) = p + BitVec.ofInt 64 0
      rw [add64, add_ofInt_zero]
      exact (off_off q _ _).trans (congrArg _ (Nat.mul_add _ _ _).symm)
    all_goals
      have ec := hl.2.1.1
      change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (slotBytes * n)) (BinOp.add.apply .W64 (BitVec.ofNat 64 896) (BitVec.ofNat 64 (slotBytes * j)))) = _ at ec
      have e2 : BinOp.add.apply .W64 (BitVec.ofNat 64 896) (BitVec.ofNat 64 (slotBytes * j)) = BitVec.ofNat 64 (slotBytes * (j + 1)) := by rw [add64, ← BitVec.ofNat_add]; exact congrArg _ (by unfold slotBytes; omega)
      have key : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (slotBytes * n)) (BitVec.ofNat 64 (slotBytes * (j + 1))) = decide (n = j + 1) := by
        rw [eq64]
        refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
        have := congrArg BitVec.toNat h
        rw [ofNat_word (by unfold slotBytes; omega), ofNat_word (by unfold slotBytes; omega)] at this
        unfold slotBytes at this
        omega
      rw [e2, key] at ec
      have T1 := fin _ st1 hl (by decide +kernel) (by decide +kernel) k1 hb hf hs
    · have hne : n ≠ j + 1 := by simpa using ec
      refine then_at (tag_one he hp hS hT ha e (j + 1) (by omega) (by omega)) hr1 ⟨hl.2.2, T1, (hl.1.regs .rax (.var 23) (by decide +kernel)), (hl.1.regs .rcx (.var 24) (by decide +kernel)), ?_⟩
      exact (hl.1.regs .rdx (.bin .add .W64 (.lit 896) (.var 25)) (by decide +kernel)).trans e2
    · have hne : n = j + 1 := by simpa using ec
      refine .done _ (.inl ⟨hl.2.2, ?_⟩)
      rw [show c.T = a + (j + 1) by omega]
      exact T1

/-- **The slots that are left behind the first `a`.** -/
theorem tag_rest (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {a n : Nat} (hT : c.T < 2 ^ 52) (ha : a + n = c.T) (hn : 0 < n) :
    Stretch k 4191 (fun m ↦ Tagged c r i X v q σ' lines P d rk sp bytes pv a m ∧ reg m .rax = BitVec.ofNat 64 n ∧ reg m .rcx = BitVec.ofNat 64 a) (AllEmpty c k r i X v q σ' lines P d rk sp bytes pv) := by
  rintro m ⟨h, hax, hcx⟩
  have H : HomeC c := he.home hS
  have hk := h.st.kept
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 (tasksN c r), q, BitVec.ofNat 64 n, BitVec.ofNat 64 a]
  have hrs : tagRestT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  refine table_walk (A := tagRestT) (st := ⟨m, _⟩) H hk h.st.at_.held.rounds.body.rbp hp wTagRest hrs trivial trivial rfl rfl ⟨h.st.r15, h.st.r12, h.st.r13, h.st.r14, hax, hcx, trivial⟩ trivial trivial trivial
    (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl hr1 k1 s1 ↦ ?_⟩, trivial⟩
  have g := fun {r : Reg64} {x : Sym} (hx : wTagRest.S0.reg r = some x) ↦ hl.1.regs r x hx
  have mul : ∀ x : Nat, BinOp.mul.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 896) = BitVec.ofNat 64 (slotBytes * x) := fun x ↦ by rw [mul64, ← BitVec.ofNat_mul, Nat.mul_comm]
  refine then_at (tag_one he hp hS hT ha n 0 (Nat.zero_add _) hn) hr1 ⟨hl.2.2, h.still he H (by omega) k1 s1 (g (x := .var 19) (by decide +kernel)) (g (x := .var 20) (by decide +kernel)) (g (x := .var 21) (by decide +kernel)) (g (x := .var 22) (by decide +kernel)),
    (g (x := .bin .mul .W64 (.var 23) (.lit 896)) (by decide +kernel)).trans (mul n), (g (x := .bin .add .W64 (.var 22) (.bin .mul .W64 (.var 24) (.lit 896))) (by decide +kernel)).trans ?_, g (x := .lit 0) (by decide +kernel)⟩
  show BinOp.add.apply .W64 q (BinOp.mul.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 896)) = _
  rw [mul, add64]

/-- **The loop that marks four slots a turn.** -/
theorem tag_four (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) (hT : c.T < 2 ^ 52) : ∀ e t, t + e = c.T / 4 → 0 < e →
    Stretch k 4180 (fun m ↦ Tagged c r i X v q σ' lines P d rk sp bytes pv (4 * t) m ∧ reg m .rax = BitVec.ofNat 64 (c.T % 4) ∧ reg m .rdx = BitVec.ofNat 64 (4 * (c.T / 4)) ∧ reg m .rcx = BitVec.ofNat 64 (4 * t) ∧
        reg m .rsi = off q (slotBytes * (4 * t)))
      (AllEmpty c k r i X v q σ' lines P d rk sp bytes pv)
  | 0, _, _, h0 => absurd h0 (Nat.lt_irrefl _)
  | e + 1, t, hj, _ => by
    rintro m ⟨h, hax, hdx, hcx, hsi⟩
    have H : HomeC c := he.home hS
    have hsl := fun (w : Nat) (hw : w < c.T) ↦ h.st.addr (o := slotBytes * w) (by unfold slotBytes; omega)
    have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
    let p := off q (slotBytes * (4 * t))
    have hp0 : p.toNat = q.toNat + slotBytes * (4 * t) := (hsl (4 * t) (by omega)).1
    have hw := (own_live h.st.kept (.head _)).2.1
    unfold NoWrap at hw
    simp only [slotBytes] at hw
    simp only [slotBytes] at hp0
    let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 (tasksN c r), q, BitVec.ofNat 64 (c.T % 4), BitVec.ofNat 64 (4 * (c.T / 4)), BitVec.ofNat 64 (4 * t), p]
    have hrs : tag4T.regions (gh c vs) = frameReg c.m0 :: [(p, 2689)] := rfl
    have hsub : ∀ x, InRange p 2689 x → InRange (slotsOf c q).1 (slotsOf c q).2 x := fun x hx ↦ by
      rw [inRange_iff (by omega), hp0] at hx
      exact (inRange_iff (by simp only [slotBytes]; omega)).mpr (by simp only [slotBytes]; omega)
    have hseen : Seen c.S c.m0 m.dmem (p, 2689) := (own_seen H h.st.kept (.head _)).part (o := slotBytes * (4 * t)) (k := 2689) (by simp only [slotBytes]; omega) (by decide)
    have e4 : BinOp.add.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * t)) = BitVec.ofNat 64 (4 * (t + 1)) := by rw [add64, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
    have fin : ∀ (lf : Leaf) (st1 : MachineState), lf.Holds (tag4T.envAt k (gh c vs) m) k st1 → (lf.S.reg .r15 = some (.var 19) ∧ lf.S.reg .r12 = some (.var 20) ∧ lf.S.reg .r13 = some (.var 21) ∧ lf.S.reg .r14 = some (.var 22)) →
        ((List.range 4).all fun u ↦ ProverX64V3Clmul.Runtime.wroteAt 1 (896 * u) 1 (.lit 0) lf.S.mem) = true → KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) st1.data → reg st1.data .rbp = reg m .rbp →
        FrSame c.m0 [] m.dmem st1.data.dmem → (∀ x, ¬ scratchRet c.m0 c.S x → ¬ InRange p 2689 x → st1.data.dmem.get? x = m.dmem.get? x) → Tagged c r i X v q σ' lines P d rk sp bytes pv (4 * (t + 1)) st1.data := by
      intro lf st1 hl ⟨a1, a2, a3, a4⟩ hw4 k1 hb hf hs
      refine ⟨h.st.step he H k1 hb hf hs hsub (hl.1.regs _ (.var 19) a1) (hl.1.regs _ (.var 20) a2) (hl.1.regs _ (.var 21) a3) (hl.1.regs _ (.var 22) a4), fun w hw' ↦ ?_⟩
      have hsw := hsl w (by omega)
      by_cases e1 : 4 * t ≤ w
      · have hu : w - 4 * t < 4 := by omega
        have h1 := hl.1.bytesAt_write (show (tag4T.regions (gh c vs))[1]? = some (p, 2689) from rfl) (show 896 * (w - 4 * t) + 1 ≤ 2689 by omega) (ProverX64V3Clmul.Runtime.wroteAt_get (List.all_eq_true.mp hw4 _ (List.mem_range.mpr hu))) 0
          (by rw [List.length_map, List.length_range]; exact Nat.one_pos)
        have ea : p + BitVec.ofNat 64 (896 * (w - 4 * t)) = off q (slotBytes * w) := (off_off q _ _).trans (congrArg _ (by unfold slotBytes; omega))
        rw [z0, ea] at h1
        rw [h1, List.getElem_map, List.getElem_range]
        exact congrArg some (show Sym.byteOf 0#64 0 = (0 : UInt8) by decide)
      · refine (hs _ (own_seen H h.st.kept (.head _) |>.stack _ hsw.2) fun e2 ↦ ?_).trans (h.tags w (by omega))
        rw [inRange_iff (by omega), hsw.1, hp0] at e2
        simp only [slotBytes] at e2
        omega
    refine own_walk (A := tag4T) (st := ⟨m, _⟩) (1, 2689) (by decide) H h.st.kept h.st.at_.held.rounds.body.rbp hp wTag4 hrs ⟨hseen, trivial⟩ ⟨trivial, trivial⟩ (V := InRange p 2689)
      (fun b n hb ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (p, 2689) = some (b, n) from hb)); exact ⟨Nat.le_refl _, fun x hx ↦ ⟨⟨_, .head _, hsub x hx⟩, hx⟩⟩) rfl rfl
      ⟨h.st.r15, h.st.r12, h.st.r13, h.st.r14, hax, hdx, hcx, hsi.trans (add_ofInt_zero _).symm, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl hr1 k1 hb hf hs ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl hr1 k1 hb hf hs ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl hr1 k1 hb hf hs ↦ ?_⟩, trivial⟩
    all_goals have T1 := fin _ st1 hl (by decide +kernel) (by decide +kernel) k1 hb hf hs
    have key : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (4 * (c.T / 4))) (BinOp.add.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * t))) = decide (c.T / 4 = t + 1) := by
      rw [e4, eq64]
      refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      have := congrArg BitVec.toNat h
      rw [ofNat_word (by omega), ofNat_word (by omega)] at this
      omega
    · have ec := hl.2.1.1
      change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (4 * (c.T / 4))) (BinOp.add.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * t)))) = true at ec
      rw [key] at ec
      have hne : c.T / 4 ≠ t + 1 := by simpa using ec
      refine then_at (tag_four he hp hS hT e (t + 1) (by omega) (by omega)) hr1 ⟨hl.2.2, T1, hl.1.regs .rax (.var 23) (by decide +kernel), hl.1.regs .rdx (.var 24) (by decide +kernel),
        (hl.1.regs .rcx (.bin .add .W64 (.lit 4) (.var 25)) (by decide +kernel)).trans e4, (hl.1.regs .rsi (.ptr 1 3584) (by decide +kernel)).trans ?_⟩
      exact (off_off q _ 3584).trans (congrArg _ (by unfold slotBytes; omega))
    all_goals
      have ec := hl.2.1.1
      have e0 := hl.2.1.2.1
      change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (4 * (c.T / 4))) (BinOp.add.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * t)))) = false at e0
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (c.T % 4)) (BitVec.ofNat 64 (c.T % 4))) (BitVec.ofNat 64 0) = _ at ec
      have hq : c.T / 4 = t + 1 := by
        have key : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (4 * (c.T / 4))) (BinOp.add.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * t))) = decide (c.T / 4 = t + 1) := by
          rw [e4, eq64]
          refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
          have := congrArg BitVec.toNat h
          rw [ofNat_word (by omega), ofNat_word (by omega)] at this
          omega
        rw [key] at e0
        simpa using e0
      have hz : decide (BitVec.ofNat 64 (c.T % 4) = 0) = decide (c.T % 4 = 0) := decide_eq_decide.mpr ⟨fun h ↦ by have := congrArg BitVec.toNat h; rw [ofNat_word (by omega)] at this; exact this, fun h ↦ by rw [h]; rfl⟩
      rw [zero64, hz] at ec
    · refine .done _ (.inl ⟨hl.2.2, ?_⟩)
      have : c.T % 4 = 0 := by simpa using ec
      have e : 4 * (t + 1) = c.T := by omega
      rw [e] at T1
      exact T1
    · have : c.T % 4 ≠ 0 := by simpa using ec
      exact then_at (tag_rest he hp hS (a := 4 * (t + 1)) (n := c.T % 4) hT (by omega) (by omega)) hr1 ⟨hl.2.2, T1, hl.1.regs .rax (.var 23) (by decide +kernel), (hl.1.regs .rcx (.bin .add .W64 (.lit 4) (.var 25)) (by decide +kernel)).trans e4⟩

/-- **All slots are marked empty** (4160 to 4201). -/
public theorem slots_empty (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 4160 (fun m ↦ Slotted c r i X v q σ' lines P d rk sp bytes pv m ∧ reg m .rax = BitVec.ofNat 64 c.T) (AllEmpty c k r i X v q σ' lines P d rk sp bytes pv) := by
  rintro m ⟨h, hax⟩
  have H : HomeC c := he.home hS
  have hk := h.kept
  obtain ⟨hT0, hT⟩ := threads_few hk
  obtain ⟨perf, eff, hTT, w1, w2⟩ := h.two
  have T0 : Tagged c r i X v q σ' lines P d rk sp bytes pv 0 m := ⟨h, fun _ hw ↦ absurd hw (Nat.not_lt_zero _)⟩
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 (tasksN c r), q, BitVec.ofNat 64 c.T, BitVec.ofNat 64 perf, BitVec.ofNat 64 eff]
  have hrs : tagT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have a32 : BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 c.T)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (c.T % 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show 3 % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have a64 : BinOp.and.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 18014398509481980) = BitVec.ofNat 64 (4 * (c.T / 4)) := by
    rw [and64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, ofNat_word (by omega), ofNat_word (by decide), ofNat_word (by omega)]
    have h1 : c.T &&& 18014398509481980 = (c.T >>> 2 &&& 4503599627370495) <<< 2 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [show 18014398509481980 = 4503599627370495 <<< 2 from rfl]
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases hj : 2 ≤ j
      · simp [hj, show 2 + (j - 2) = j by omega]
      · simp [hj]
    rw [h1, show 4503599627370495 = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hT)]
    omega
  have hlt : CmpOp.ult.apply .W64 (BinOp.sub.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3) = decide (c.T < 4) := by
    rw [add64, ← BitVec.ofNat_add, hTT, sub64, subE (by omega), ult64, ofNat_word (by omega), ofNat_word (by decide)]
    exact decide_eq_decide.mpr (by omega)
  have hz : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 c.T)) (BitVec.ofNat 64 0) = false := by
    rw [zero64, decide_eq_false_iff_not]
    exact fun h ↦ by have := congrArg BitVec.toNat h; rw [ofNat_word (by omega)] at this; exact absurd this (by show ¬ c.T = 0; omega)
  refine table_walk (A := tagT) (st := ⟨m, _⟩) H hk h.at_.held.rounds.body.rbp hp wTag hrs trivial trivial rfl rfl ⟨h.r15, h.r12, h.r13, h.r14, hax, trivial⟩
    ⟨frame_in H hrs (.ofNat h.count.1), frame_in H hrs (.ofNat w1), frame_in H hrs (.ofNat w2), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ _ _ ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl hr1 k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl hr1 k1 s1 ↦ ?_⟩, trivial⟩
  · exact absurd (hz.symm.trans hl.2.1.1) (by decide)
  all_goals
    have ec := hl.2.1.1
    change (!CmpOp.ult.apply .W64 (BinOp.sub.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)) = _ at ec
    rw [hlt] at ec
  · have hge : ¬ c.T < 4 := by simpa using ec
    refine then_at (tag_four he hp hS hT (c.T / 4) 0 (Nat.zero_add _) (by omega)) hr1 ⟨hl.2.2, T0.still he H (Nat.zero_le _) k1 s1 (hl.1.regs _ (.var 19) (by decide +kernel)) (hl.1.regs _ (.var 20) (by decide +kernel)) (hl.1.regs _ (.var 21) (by decide +kernel))
      (hl.1.regs _ (.var 22) (by decide +kernel)), (hl.1.regs .rax (.bin .and .W32 (.un .trunc .W32 (.var 23)) (.lit 3)) (by decide +kernel)).trans a32, (hl.1.regs .rdx (.bin .and .W64 (.var 23) (.lit 18014398509481980)) (by decide +kernel)).trans a64,
      hl.1.regs .rcx (.lit 0) (by decide +kernel), (hl.1.regs .rsi (.var 22) (by decide +kernel)).trans (BitVec.add_zero q).symm⟩
  · have hge : c.T < 4 := by simpa using ec
    refine then_at (tag_rest he hp hS (a := 0) (n := c.T) hT (Nat.zero_add _) hT0) hr1 ⟨hl.2.2, T0.still he H (Nat.zero_le _) k1 s1 (hl.1.regs _ (.var 19) (by decide +kernel)) (hl.1.regs _ (.var 20) (by decide +kernel)) (hl.1.regs _ (.var 21) (by decide +kernel))
      (hl.1.regs _ (.var 22) (by decide +kernel)), (hl.1.regs .rax (.bin .and .W32 (.un .trunc .W32 (.var 23)) (.lit 3)) (by decide +kernel)).trans (a32.trans (by rw [Nat.mod_eq_of_lt hge])), hl.1.regs .rcx (.lit 0) (by decide +kernel)⟩

end

end

#guard_axioms slots_empty

end ProverAsm.Bus.X64.Table.Prove.Bind
