module

public import ProverAsm.Bus.X64.Table.Prove.Bind.SmallCall
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Bus.X64.Table.Prove.Bind.FewWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.FewWalks
import ProverAsm.Bus.X64.Table.Prove.Bind.FewVals
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.Reach
import ProverAsm.FieldE.Equiv
import ProverAsm.Heavy

/-!
# A turn of the loop that binds the challenge: the fold of sixteen rows (3577 to 4135)

The state has two vectors a column. `pair_turn` folds one vector of the lower half with its partner in the upper one, `pair_loop` all, and `pair` is the stretch, to the call of `message_small`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.FieldE (F192 toE_add toE_mul)
open ProverX64V3Clmul.KeccakGkr.RowsSums (den limbN limb)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

/-- What a turn of the loop writes of the frame. -/
def pairL : List (Nat × Nat) := [(32, 64), (96, 128), (160, 192), (224, 256), (320, 352), (352, 384), (384, 416), (480, 512), (576, 608), (1120, 1152), (1312, 1344)]

/-- What its head writes. -/
def splatL : List (Nat × Nat) := [(192, 224), (256, 288), (1024, 1056), (1088, 1120), (1408, 1440), (1440, 1472)]

/-- The challenge lies spread in the frame. -/
def Spread (c : TCall) (rk : E) (m : MachineData) : Prop :=
  ∀ p ∈ splats, ∀ j < 4, ∀ el : Nat → F192, el 16 = F192.ofE rk → ByteWord m.dmem (gf c.m0 (p.1 + 8 * j)) 8 (den (limbN el) (nms p.2))

/-- The registers of the loop at vector `j` of `w`. -/
structure PairRegs (c : TCall) (r i : Nat) (P : Ptrs) (a : BitVec 64) (w j : Nat) (r13 : BitVec 64) (m : MachineData) : Prop where
  keep : Regs i P m
  r8 : reg m .r8 = P.eqr.1
  r9 : reg m .r9 = BitVec.ofNat 64 (2 ^ varAt c.a r / 2)
  r13 : reg m .r13 = r13
  rdx : reg m .rdx = a
  rcx : reg m .rcx = BitVec.ofNat 64 w
  rsi : reg m .rsi = a + 160#64
  rdi : reg m .rdi = a + BitVec.ofNat 64 (192 * w + 160)
  r11 : reg m .r11 = BitVec.ofNat 64 (192 * j)
  r10 : reg m .r10 = BitVec.ofNat 64 (192 * w)

/-- Half of the vectors, as the code computes the smaller of two halves. -/
theorem half_min {w : Nat} (hw : w < 2 ^ 60) : BinOp.shr.apply .W64 (BitVec.ofNat 64 (2 * w)) 1#64 = BitVec.ofNat 64 w ∧
    BinOp.sub.apply .W64 (BitVec.ofNat 64 (2 * w)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 w := by
  have hs : shiftCount .W64 1#64 = 1 := rfl
  refine ⟨?_, ?_⟩ <;> simp only [BinOp.apply, low_W64, ext_W64, hs] <;> apply BitVec.eq_of_toNat_eq
  · show (BitVec.ofNat 64 (2 * w) >>> 1).toNat = (BitVec.ofNat 64 w).toNat
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · show (BitVec.ofNat 64 (2 * w) - BitVec.ofNat 64 w).toNat = (BitVec.ofNat 64 w).toNat
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

theorem shl6 {w : Nat} : BinOp.shl.apply .W64 (BitVec.ofNat 64 w) 6#64 = BitVec.ofNat 64 (64 * w) := by
  have hs : shiftCount .W64 6#64 = 6 := rfl
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 w <<< 6).toNat = (BitVec.ofNat 64 (64 * w)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- Half the vectors, and the smaller half, as the head of the loop has them. -/
abbrev hlfS : Sym := .bin .shr .W64 (.var 22) (.lit 1)
abbrev minS : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 22) hlfS) hlfS)) hlfS (.bin .sub .W64 (.var 22) hlfS)

theorem eval_min [Kraken.Labels] {env : Env} {w : Nat} (hw : w < 2 ^ 60) (h : env.vars 22 = BitVec.ofNat 64 (2 * w)) : hlfS.eval env = BitVec.ofNat 64 w ∧ minS.eval env = BitVec.ofNat 64 w := by
  obtain ⟨h1, h2⟩ := half_min hw
  have e1 : hlfS.eval env = BitVec.ofNat 64 w := by
    show BinOp.shr.apply .W64 (env.vars 22) 1#64 = _
    rw [h, h1]
  have e2 : (Sym.bin .sub .W64 (.var 22) hlfS).eval env = BitVec.ofNat 64 w := by
    show BinOp.sub.apply .W64 (env.vars 22) (hlfS.eval env) = _
    rw [e1, h, h2]
  refine ⟨e1, ?_⟩
  show (if _ then hlfS.eval env else (Sym.bin .sub .W64 (.var 22) hlfS).eval env) = _
  rw [e1, e2, ite_self]

section
variable [Host] {c : TCall} {k r i : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m m0 : MachineData} {X : State} {v : BitVec 64 × Nat}
  {T : Table} {n w j : Nat} {r13 : BitVec 64} {s0 st : MachineState} {R : MachineState → Prop}

/-- A lower vector folded with its partner, `w` vectors on. -/
abbrev pairY (X : State) (rk : E) (w u l : Nat) : E := X u l + (X u l + X (u + w) l) * rk

/-- **One vector is folded.** -/
theorem pair_turn (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (h0 : Held c r i n T σ' lines P d rk sp bytes pv m0) (hb : (bufOf P i).state = some v) (hX : T.state = some X) (hN : 2 * w ≤ v.2) (hj : j < w)
    (h : Going c pairL σ' lines P pv i v.1 (2 * w) X (pairY X rk w) m0 j st.data) (hc : Spread c rk st.data) (g : PairRegs c r i P v.1 w j r13 st.data) (hpc : st.pc = Host.addrOf (k + 3607)) (hr : Reaches s0 st)
    (cont : ∀ st', Reaches s0 st' → Going c pairL σ' lines P pv i v.1 (2 * w) X (pairY X rk w) m0 (j + 1) st'.data → Spread c rk st'.data → PairRegs c r i P v.1 w (j + 1) r13 st'.data →
      (j + 1 < w → st'.pc = Host.addrOf (k + 3607)) → (¬ j + 1 < w → st'.pc = Host.addrOf (k + 3782)) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨a1, a2, a3, -, -, -⟩, -, hv⟩ := h0.vecs he H hb hX
  obtain ⟨-, e1, t1, -⟩ := hv j (by omega)
  obtain ⟨-, e2, t2, -⟩ := hv (j + w) (by omega)
  have hk := h.kept
  -- The same regions at the machine now.
  have hblk := (h0.state_seen he H hb (by omega)).1
  have part : ∀ u < v.2, Seen c.S c.m0 st.data.dmem (off v.1 (192 * u), 192) := fun u hu ↦ (own_seen H hk hblk).part (o := 192 * u) (k := 192) (by simp only; omega) (by decide)
  have s1 := part j (by omega)
  have s2 := part (j + w) (by omega)
  obtain ⟨n1, n2, n3, n4⟩ := nib32 he H hk
  have hap : ∀ u < v.2, Apart (addrOf ".LCPI336_6") 32 (off v.1 (192 * u)) 192 := fun u hu ↦ by
    have := n4 _ hblk
    have e : (off v.1 (192 * u)).toNat = v.1.toNat + 192 * u := toNat_add_ofNat _ _ (by omega)
    unfold Apart at this ⊢
    rw [e]
    simp only at this
    omega
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), v.1, BitVec.ofNat 64 w, P.eqr.1, BitVec.ofNat 64 (2 ^ varAt c.a r / 2), r13, off v.1 (192 * j), off v.1 (192 * (j + w)), addrOf ".LCPI336_6",
    v.1 + 160#64, v.1 + BitVec.ofNat 64 (192 * w + 160), BitVec.ofNat 64 (192 * j), BitVec.ofNat 64 (192 * w)]
  have hrs : pairT.regions (gh c vs) = frameReg c.m0 :: [(off v.1 (192 * j), 192), (off v.1 (192 * (j + w)), 192), (addrOf ".LCPI336_6", 32)] := rfl
  have hsep : SepRo pairT.ro 1 [(off v.1 (192 * j), 192), (off v.1 (192 * (j + w)), 192), (addrOf ".LCPI336_6", 32)] := by
    refine ⟨⟨.inr ?_, .inr (hap j (by omega)).symm, trivial⟩, ⟨.inl (by decide), trivial⟩, trivial, trivial⟩
    unfold Apart
    rw [e1, e2]
    omega
  have hr3 : ∀ x ∈ [(off v.1 (192 * j), 192), (off v.1 (192 * (j + w)), 192), (addrOf ".LCPI336_6", 32)], Seen c.S c.m0 st.data.dmem x := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hwf := tmpl_wf (st := st) (k := k) H hk hrs hr3 hsep
  have cW : RegionsIn [(1, 192)] P i (P.blocks c.a.n ++ pv.block 1) (pairT.regions (gh c vs)) := fun p hp ↦ by
    rw [List.mem_singleton.mp hp]
    refine ⟨Nat.one_ne_zero, fun b n hb ↦ ?_⟩
    rw [hrs] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact ⟨Nat.le_refl _, t1⟩
  -- The values.
  have x1 := h.vecs j (by omega)
  have x2 := h.vecs (j + w) (by omega)
  rw [ite_eq_right (by omega)] at x1 x2
  obtain ⟨f, f1, f2⟩ := x8At_iff.mp x1
  obtain ⟨f', f3, f4⟩ := x8At_iff.mp x2
  let el : Nat → F192 := fun x ↦ if x < 8 then f x else if x < 16 then f' (x - 8) else F192.ofE rk
  have ea : ∀ l < 8, el l = f l := fun l hl ↦ ite_eq_left hl
  have eb : ∀ l < 8, el (8 + l) = f' l := fun l hl ↦ by
    show (if 8 + l < 8 then _ else if 8 + l < 16 then f' (8 + l - 8) else _) = _
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have tab : ∀ p ∈ pairE, p.1.eval (pairT.envAt k (gh c vs) st.data) = den (limbN el) p.2 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact vecE_ok hwf (r := 1) rfl f1 ea p hp
      · exact vecE_ok hwf (r := 2) rfl f3 eb p hp
    · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      have hq' := (by decide : ∀ q ∈ splats, q.1 + 40 ≤ 3848) q hq
      have ht := List.mem_range.mp ht
      refine load_at hwf (r := 0) (n := 3848) (a := (frameReg c.m0).1) rfl (by omega) ?_
      rw [H.slot]
      exact hc q hq t ht el rfl
  have al : ∀ u < v.2, (off v.1 (192 * u)).toNat % 32 = 0 := fun u hu ↦ by rw [show (off v.1 (192 * u)).toNat = v.1.toNat + 192 * u from toNat_add_ofNat _ _ (by omega)]; omega
  have w3 : ∀ o q, (o, q) ∈ [((0 : Nat), ProverAsm.Field.Lanes.tab0), (8, ProverAsm.Field.Lanes.tab1), (16, ProverAsm.Field.Lanes.tab0), (24, ProverAsm.Field.Lanes.tab1)] →
      ByteWord st.data.dmem ((pairT.envAt k (gh c vs) st.data).base 3 + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 q) := n2
  have fin : ∀ (st1 : MachineState), Match (pairT.envAt k (gh c vs) st.data) wPair.S0 st1.data → Reaches s0 st1 → KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st1.data →
      Touch c pairL P pv i st.data st1.data → (∀ q, ¬ scratchRet c.m0 c.S q → (∀ p ∈ [(1, 0, 192)], ∀ b n, (pairT.regions (gh c vs))[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) →
        st1.data.dmem.get? q = st.data.dmem.get? q) → (j + 1 < w → st1.pc = Host.addrOf (k + 3607)) → (¬ j + 1 < w → st1.pc = Host.addrOf (k + 3782)) → Eventually (step1 Host.exe) R st1 := by
    intro st1 hM r1 k1 t1 same p1 p2
    refine cont st1 r1 (h.step he H h0 hb hX (by omega) hN k1 t1 (fun q hq hx ↦ same q hq fun p hp b n hb ↦ ?_) ?_) (fun p hp t ht el' hel ↦ ?_) ?_ p1 p2
    · rw [List.mem_singleton.mp hp] at hb ⊢
      rw [hrs] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [inRange_iff s1.noWrap] at hx
      simpa using hx
    · refine x8_congr (leaf_vec hM tab (r := 1) pair_terms rfl (f := fun l ↦ (f l).add (ProverAsm.FieldE.mul ((f l).add (f' l)) (F192.ofE rk))) fun l hl q hq ↦ ?_) fun l hl ↦ ?_
      · rw [pairOut, den_fold _ _ _ _ hq, ea l hl, eb l hl]
        rfl
      · simp only [toE_add, toE_mul, f2 l hl, f4 l hl]
        rfl
    · have hq' := (by decide : ∀ q ∈ splats, q.1 + 32 ≤ 3840 ∧ ∀ j < 4, clear pairL (q.1 + 8 * j) = true) p hp
      intro b hb
      exact (t1.frame.byte (hq'.2 t ht) (by show _ ≤ 3840; omega) hb).trans (hc p hp t ht el' hel b hb)
    · have rg := fun {q : Reg64} {x : Sym} (hx : wPair.S0.reg q = some x) ↦ hM.regs q x hx
      refine ⟨⟨rg (x := .lit 10293942005418276) (by decide +kernel), rg (x := .var 19) (by decide +kernel), rg (x := .var 20) (by decide +kernel)⟩, rg (x := .var 23) (by decide +kernel), rg (x := .var 24) (by decide +kernel),
        rg (x := .var 25) (by decide +kernel), rg (x := .var 21) (by decide +kernel), rg (x := .var 22) (by decide +kernel), rg (x := .var 29) (by decide +kernel), rg (x := .var 30) (by decide +kernel), ?_,
        rg (x := .var 32) (by decide +kernel)⟩
      refine (rg (x := .bin .add .W64 (.lit 192) (.var 31)) (by decide +kernel)).trans ((add64 _ _).trans ?_)
      show BitVec.ofNat 64 192 + BitVec.ofNat 64 (192 * j) = _
      rw [← BitVec.ofNat_add]
      congr 1
      omega
  refine bind_walk [(1, 192)] H rfl hk (h.touch.rbp.trans h0.rounds.body.rbp) hp wPair hrs ⟨s1, s2, n1, trivial⟩ hsep cW hpc rfl ⟨g.keep.r14, g.keep.r12, g.r8, g.r9, g.r13, g.keep.r15, g.rdx, g.rcx, g.rsi, g.rdi, g.r11, g.r10, trivial⟩
    ⟨w3 0 _ (by simp), w3 8 _ (by simp), w3 16 _ (by simp), w3 24 _ (by simp), trivial⟩ ⟨rfl, trivial⟩ ⟨?_, ?_, trivial⟩ (fun _ h ↦ by cases h) (fun p hp ↦ ?_) ⟨trivial, trivial, trivial⟩ hr
    ⟨⟨8, pairL, [(1, 0, 192)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 t1 same ↦ fin st1 hl.1 r1 k1 t1 same (fun _ ↦ hl.2.2) fun hn ↦ ?_⟩,
      ⟨8, pairL, [(1, 0, 192)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 t1 same ↦ fin st1 hl.1 r1 k1 t1 same (fun hn ↦ ?_) fun _ ↦ hl.2.2⟩, trivial⟩
  · refine (add64 _ _).trans ?_
    show v.1 + 160#64 + BitVec.ofNat 64 (192 * j) = v.1 + BitVec.ofNat 64 (192 * j) + BitVec.ofNat 64 160
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (160#64)]
  · refine (add64 _ _).trans ?_
    show v.1 + BitVec.ofNat 64 (192 * w + 160) + BitVec.ofNat 64 (192 * j) = v.1 + BitVec.ofNat 64 (192 * (j + w)) + BitVec.ofNat 64 160
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  · rcases List.mem_append.mp hp with hp | hp
    · exact frame_bounds H hrs (bs := [32, 96, 160, 192, 224, 256, 320, 352, 384, 480, 576, 1024, 1088, 1120, 1312, 1408, 1440].map (·, 32)) (by decide) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact align_ok (e := 5) rfl (by decide) (al j (by omega))
    · exact align_ok (e := 5) rfl (by decide) (al (j + w) (by omega))
    · exact align_ok (e := 5) rfl (by decide) n3
  all_goals
    exfalso
    have ec := hl.2.1.1
  · change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (192 * w)) (BinOp.add.apply .W64 (BitVec.ofNat 64 192) (BitVec.ofNat 64 (192 * j)))) = true at ec
    rw [add64, eq64, ← BitVec.ofNat_add, Bool.not_eq_true', decide_eq_false_iff_not] at ec
    exact ec (by congr 1; omega)
  · change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (192 * w)) (BinOp.add.apply .W64 (BitVec.ofNat 64 192) (BitVec.ofNat 64 (192 * j)))) = false at ec
    rw [add64, eq64, ← BitVec.ofNat_add, Bool.not_eq_false', decide_eq_true_eq] at ec
    have := congrArg BitVec.toNat ec
    rw [ofNat_word (by omega), ofNat_word (by omega)] at this
    omega

/-- **All vectors are folded.** -/
theorem pair_loop (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (h0 : Held c r i n T σ' lines P d rk sp bytes pv m0) (hb : (bufOf P i).state = some v) (hX : T.state = some X) (hN : 2 * w ≤ v.2)
    (cont : ∀ st', Reaches s0 st' → Going c pairL σ' lines P pv i v.1 (2 * w) X (pairY X rk w) m0 w st'.data → PairRegs c r i P v.1 w w r13 st'.data → st'.pc = Host.addrOf (k + 3782) → Eventually (step1 Host.exe) R st') :
    ∀ (e j : Nat) (st : MachineState), j + e + 1 = w → Going c pairL σ' lines P pv i v.1 (2 * w) X (pairY X rk w) m0 j st.data → Spread c rk st.data → PairRegs c r i P v.1 w j r13 st.data →
      st.pc = Host.addrOf (k + 3607) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | 0, j, st, hw, h, hc, g, hpc, hr => pair_turn he H hp h0 hb hX hN (by omega) h hc g hpc hr fun st' r1 h1 _ g1 _ p2 ↦ by
    have e : j + 1 = w := by omega
    exact cont st' r1 (e ▸ h1) (by rw [e] at g1; exact g1) (p2 (by omega))
  | e + 1, j, st, hw, h, hc, g, hpc, hr => pair_turn he H hp h0 hb hX hN (by omega) h hc g hpc hr fun st' r1 h1 c1 g1 p1 _ ↦
    pair_loop he H hp h0 hb hX hN cont e (j + 1) st' (by omega) h1 c1 g1 (p1 (by omega)) r1

/-- **The fold of sixteen rows.** -/
public theorem pair (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 3577 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ varAt c.a r = 3) (At k 4135 fun m ↦ ∃ X v, SmallAt c r i X v σ' lines P d rk sp bytes pv m) := by
  rintro m ⟨h, hm⟩
  have H : HomeC c := he.home hS
  have hk := h.held.keptC H
  have hi := h.held.lt
  obtain ⟨X, hX⟩ := (he.active h.held.words.lt h.held.run hi).2.2 h.active
  obtain ⟨v, hb⟩ := h.held.buffer he (X := X) hX
  let w := (tabOf c.a r i d).form.width
  have hw0 : 0 < w := by show 0 < 1 + 2 * _; omega
  have hV : stateVecs w (rowsAt c.a r) = 2 * w := by unfold stateVecs rowsAt; rw [hm]; rfl
  have hV' : stateVecs w (rowsAt c.a (r + 1)) = w := by
    have : varAt c.a (r + 1) = 2 := by unfold varAt at hm ⊢; omega
    unfold stateVecs rowsAt
    rw [this]
    exact Nat.one_mul _
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, -, -⟩ := h.held.vecs he H hb (X := X) hX
  change stateVecs w _ ≤ _ at a1
  change UsizeAt _ _ (stateVecs w _) at a5
  rw [hV] at a1 a5
  obtain ⟨s1, s2⟩ := h.held.rec_seen H
  have gz : ∀ o j : Nat, gf c.m0 o + BitVec.ofNat 64 j = gf c.m0 (o + j) := fun o j ↦ (gf_add c.m0 o j).symm
  obtain ⟨c0, c1, c2⟩ := h.chal
  let N := BitVec.ofNat 64 (2 * w)
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), v.1, N, P.eqr.1, BitVec.ofNat 64 (2 ^ varAt c.a r / 2), reg m .r13, (F192.ofE rk).c0, (F192.ofE rk).c1, (F192.ofE rk).c2]
  have hrs : pairHeadT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224)] := rfl
  obtain ⟨hh1, hmin⟩ := eval_min (env := pairHeadT.envAt k (gh c vs) m) (w := w) (by omega) rfl
  refine table_walk (st := ⟨m, _⟩) H hk h.held.rounds.body.rbp hp wPairHead hrs ⟨s1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.regs.r14, h.regs.r12, h.r8, h.r9, rfl, h.regs.r15.trans (add_ofInt_zero _).symm, trivial⟩
    ⟨.of (ProverAsm.Bus.X64.wordAt_of_usizeAt a4) rfl, .ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt a5), frame_in H hrs (.of c0 rfl), frame_in H hrs (.of (gz 976 8 ▸ c1) rfl), frame_in H hrs (.of (gz 976 16 ▸ c2) rfl), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (bs := [(192, 32), (256, 32), (1024, 32), (1088, 32), (1408, 32), (1440, 32)]) rfl (by decide) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, splatL, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 t1 ↦ ?_⟩, trivial⟩
  · exfalso
    have ec : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (minS.eval (pairHeadT.envAt k (gh c vs) m)) (minS.eval (pairHeadT.envAt k (gh c vs) m))) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [zero64, decide_eq_true_eq] at ec
    have := congrArg BitVec.toNat (hmin.symm.trans ec)
    rw [ofNat_word (by omega)] at this
    change w = 0 at this
    omega
  have h1 := h.held.stay he H t1 k1 (by decide)
  obtain ⟨-, vec, -⟩ := h1.vecs he H hb (X := X) hX
  change ∀ u < stateVecs w _, _ at vec
  rw [hV] at vec
  have rg := fun {q : Reg64} {x : Sym} (hx : wPairHead.S1.reg q = some x) ↦ hl.1.regs q x hx
  have h10 : reg st1.data .r10 = BitVec.ofNat 64 (192 * w) := by
    refine (rg (x := .bin .add .W64 (.bin .shl .W64 minS (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 minS (.lit 6)) (.lit 2))) (by decide +kernel)).trans ?_
    show BinOp.add.apply .W64 (BinOp.shl.apply .W64 (minS.eval (pairHeadT.envAt k (gh c vs) m)) 6#64) (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (minS.eval (pairHeadT.envAt k (gh c vs) m)) 6#64) 2#64) = _
    rw [hmin]
    simp only [shl6, add64, mul64]
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    omega
  have hdi : reg st1.data .rdi = v.1 + BitVec.ofNat 64 (192 * w + 160) := by
    refine (rg (x := .bin .add .W64 (.lit 160) (.bin .add .W64 (.var 21) (.bin .shl .W64 (.bin .add .W64 hlfS (.bin .mul .W64 hlfS (.lit 2))) (.lit 6)))) (by decide +kernel)).trans ?_
    show BinOp.add.apply .W64 160#64 (BinOp.add.apply .W64 v.1 (BinOp.shl.apply .W64 (BinOp.add.apply .W64 (hlfS.eval (pairHeadT.envAt k (gh c vs) m)) (BinOp.mul.apply .W64 (hlfS.eval (pairHeadT.envAt k (gh c vs) m)) 2#64)) 6#64)) = _
    rw [hh1]
    simp only [add64, mul64]
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, shl6, BitVec.add_comm, BitVec.add_assoc, show (160#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl, ← BitVec.ofNat_add]
    congr 2
    omega
  refine pair_loop (s0 := ⟨m, Host.addrOf (k + 3577)⟩) (r13 := reg m .r13) (w := w) he H hp h1 hb (X := X) hX a1 ?_ (w - 1) 0 st1 (by omega)
    ⟨k1, ⟨rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl, fun u hu ↦ by rw [ite_eq_right (Nat.not_lt_zero u)]; exact vec u hu⟩ (fun p hpm t ht el hel ↦ ?_)
    ⟨⟨rg (x := .lit 10293942005418276) (by decide +kernel), (rg (x := .ptr 1 0) (by decide +kernel)).trans (add_ofInt_zero _), rg (x := .var 20) (by decide +kernel)⟩, rg (x := .var 23) (by decide +kernel),
      rg (x := .var 24) (by decide +kernel), rg (x := .var 25) (by decide +kernel), rg (x := .var 21) (by decide +kernel), (rg (x := .bin .shr .W64 (.var 22) (.lit 1)) (by decide +kernel)).trans hh1,
      (rg (x := .bin .add .W64 (.var 21) (.lit 160)) (by decide +kernel)).trans (add64 _ _), hdi, rg (x := .lit 0) (by decide +kernel), h10⟩ hl.2.2 r1
  · -- After the loop: the length.
    intro st2 r2 G g2 pc2
    have hh2 := G.kept
    have R2 : Seen c.S c.m0 st2.data.dmem (recOf P i, 224) := by
      have hm := tables_mem (c := c) (P := P) (pv := pv)
      exact (own_seen H hh2 hm).part (o := tableBytes * i) (k := tableBytes) (by simp only [tableBytes]; omega) (by decide)
    let vs2 : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), v.1, BitVec.ofNat 64 w, P.eqr.1, BitVec.ofNat 64 (2 ^ varAt c.a r / 2), reg m .r13]
    have hrs2 : pairEndT.regions (gh c vs2) = frameReg c.m0 :: [(recOf P i, 224)] := rfl
    have cW : RegionsIn [(1, 224)] P i (P.blocks c.a.n ++ pv.block 1) (pairEndT.regions (gh c vs2)) := fun p hp ↦ by
      rw [List.mem_singleton.mp hp]
      refine ⟨Nat.one_ne_zero, fun b n hb ↦ ?_⟩
      rw [hrs2] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact ⟨Nat.le_refl _, s2⟩
    refine bind_walk [(1, 224)] H rfl hh2 (G.touch.rbp.trans h1.rounds.body.rbp) hp wPairEnd hrs2 ⟨R2, trivial⟩ ⟨trivial, trivial⟩ cW pc2 rfl
      ⟨g2.keep.r14, g2.keep.r12, g2.r8, g2.r9, g2.r13, g2.keep.r15.trans (add_ofInt_zero _).symm, g2.rdx, g2.rcx, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial⟩ r2
      ⟨⟨8, [], [(1, 168, 176)], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 t3 same ↦ .done _ (.inl ⟨hl3.2.2, X, v, ?_⟩)⟩, trivial⟩
    have hreg : (pairEndT.regions (gh c vs2))[1]? = some (recOf P i, 224) := by rw [hrs2]; rfl
    have rg3 := fun {q : Reg64} {x : Sym} (hx : wPairEnd.S0.reg q = some x) ↦ hl3.1.regs q x hx
    have hwr := R2.noWrap
    unfold NoWrap at hwr
    simp only at hwr
    obtain ⟨-, -, hv⟩ := h1.vecs he H hb (X := X) hX
    refine ⟨?_, ⟨rg3 (x := .lit 10293942005418276) (by decide +kernel), (rg3 (x := .ptr 1 0) (by decide +kernel)).trans (add_ofInt_zero _), rg3 (x := .var 20) (by decide +kernel)⟩, h.pos, h.active, hX, by omega, hb,
      rg3 (x := .var 21) (by decide +kernel), rg3 (x := .var 22) (by decide +kernel), rg3 (x := .var 23) (by decide +kernel), rg3 (x := .var 24) (by decide +kernel), ?_⟩
    · refine h1.folded he H hb hX (G.touch.trans t3) k3 (fun o n ho h168 j hj ↦ ?_) ?_ ?_ (fun u hu ↦ ?_)
      · simp only [tableBytes] at ho
        have e : (off (recOf P i) o + BitVec.ofNat 64 j).toNat = (recOf P i).toNat + (o + j) := by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
        have hin : InRange (recOf P i) 224 (off (recOf P i) o + BitVec.ofNat 64 j) := (inRange_iff hwr).mpr (by rw [e]; omega)
        refine (same _ (R2.stack _ hin) fun p hp b n hb ↦ ?_).trans ?_
        · rw [List.mem_singleton.mp hp] at hb ⊢
          rw [hreg] at hb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          rw [e]
          simp only
          omega
        · have := G.rcd (o + j) (by simp only [tableBytes]; omega)
          rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      · have h2 : ProverAsm.Runtime.WordAt st3.data.dmem (recOf P i + BitVec.ofNat 64 168) 8 (BitVec.ofNat 64 w).toNat := leaf_word hl3.1 (r := 1) (o := 168) (v := .var 22) (by decide +kernel) hreg
        rw [ofNat_word (by omega)] at h2
        show UsizeAt _ _ (stateVecs w _)
        rw [hV']
        exact ProverAsm.Bus.X64.usizeAt_of_wordAt h2 (by omega)
      · show stateVecs w _ ≤ stateVecs w _
        rw [hV, hV']
        omega
      · change u < stateVecs w _ at hu
        rw [hV'] at hu
        obtain ⟨s5, e5, -, s6⟩ := hv u (by omega)
        have hx := G.vecs u (by omega)
        rw [ite_eq_left hu] at hx
        refine x8_congr (x8_keep hx (Same.of_range fun q hq ↦ same q (s5.stack q hq) fun p hp b n hb hx ↦ ?_)) fun l hl ↦ ?_
        · rw [List.mem_singleton.mp hp] at hb hx
          rw [hreg] at hb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          simp only at hx
          exact not_both_of_apart s6 hwr s5.noWrap ((inRange_iff hwr).mpr (by omega)) hq
        · have e8 : 2 ^ varAt c.a r = 8 := by rw [hm]; rfl
          simp only [foldOf, foldAndMessage, foldSmall, e8]
          exact (congrFun (ite_eq_left (show u < (tabOf c.a r i d).form.width from hu)) l).symm
    · rw [show reg st3.data .r13 = reg m .r13 from rg3 (x := .var 25) (by decide +kernel)]
      exact h.one
  · have hq := List.mem_range.mpr ht
    have hs := List.all_eq_true.mp (List.all_eq_true.mp splat_terms p hpm) t hq
    have hq' := (by decide : ∀ q ∈ splats, q.1 + 40 ≤ 3848) p hpm
    have := leaf_terms hl.1 (b := limbN el) (fun q hq ↦ ?_) hs (show (pairHeadT.regions (gh c vs))[0]? = some (frameReg c.m0) by rw [hrs]; rfl)
    · have e : (frameReg c.m0).1 + BitVec.ofNat 64 (p.1 + 8 * t + 8) = gf c.m0 (p.1 + 8 * t) := H.slot _
      rw [e] at this
      exact .of this rfl
    · simp only [chalE, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> refine Eq.trans ?_ (den_one _ _).symm <;> unfold limbN <;> simp only [Nat.reduceDiv, Nat.reduceMod, hel] <;> rfl

end

#guard_axioms pair_turn
#guard_axioms pair

end ProverAsm.Bus.X64.Table.Prove.Bind
