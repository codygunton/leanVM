module

public import ProverAsm.Bus.X64.Table.Prove.Bind.SmallCall
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Bus.X64.Table.Prove.Bind.Pair
import all ProverAsm.Bus.X64.Table.Prove.Bind.Pair
import ProverAsm.Bus.X64.Table.Prove.Eval.Proof
import ProverAsm.Bus.X64.Table.Prove.Bind.FewWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.FewWalks
import ProverAsm.Bus.X64.Table.Prove.Bind.FewVals
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.Reach
import ProverAsm.FieldE.Equiv
import ProverAsm.Heavy

/-!
# A turn of the loop that binds the challenge: the fold of four or eight rows (3853 to 4135)

The state has one vector a column, of `2 h` rows. `lane_turn` folds the lanes of one vector, for `h` of 2 and 4 by a walk each (`LaneWalk`), `lane_loop` those of all, and `lane` is the stretch, to the call of
`message_small`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.FieldE (F192 toE_add toE_mul)
open ProverX64V3Clmul.Field.Powers (eval_xr)
open ProverX64V3Clmul.KeccakGkr.RowsSums (den limbN limb)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

/-- What a turn of the loop writes of the frame. -/
def laneL : List (Nat × Nat) := [(32, 40), (96, 104), (160, 168), (192, 200), (224, 232), (256, 264), (352, 360), (384, 392), (480, 488), (576, 584), (704, 896)]

/-- What its head writes. -/
def oneL : List (Nat × Nat) := [(320, 328), (1024, 1032), (1088, 1092), (1120, 1128), (1312, 1320), (1408, 1416), (1440, 1448), (2144, 2152)]

/-- The two lanes of an SSE register, the others zero. -/
def two (x y : BitVec 64) (j : Nat) : BitVec 64 := if j = 0 then x else if j = 1 then y else 0#64

/-- The challenge in the loop's registers. -/
structure Chal (rk : E) (m : MachineData) : Prop where
  mm0 : ∀ j < 8, lane64 (m.zmms.get512 .mm0) j = two (F192.ofE rk).c0 (F192.ofE rk).c1 j
  mm1 : ∀ j < 8, lane64 (m.zmms.get512 .mm1) j = two (F192.ofE rk).c2 ((F192.ofE rk).c0 ^^^ (F192.ofE rk).c1) j
  mm2 : ∀ j < 8, lane64 (m.zmms.get512 .mm2) j = two ((F192.ofE rk).c0 ^^^ (F192.ofE rk).c2) ((F192.ofE rk).c1 ^^^ (F192.ofE rk).c2) j

theorem vec_two [Kraken.Labels] {env : Env} {a b : Sym} {x y : BitVec 64} {z : BitVec 512} (ha : a.eval env = x) (hb : b.eval env = y) : VecOk env [a, b] z ↔ ∀ j < 8, lane64 z j = two x y j := by
  have e : ∀ j < 8, (vlaneAt [a, b] j).eval env = two x y j := fun j hj ↦ by
    interval_cases j <;> first | exact ha | exact hb | rfl
  exact ⟨fun h j hj ↦ (h j (by omega)).trans (e j hj), fun h j hj ↦ (h j (by omega)).trans (e j (by omega)).symm⟩

/-- **A walk of one turn**, for `h` lanes a half. -/
structure LaneWalk (h : Nat) (S : SState) : Prop where
  run : run tableCode ProverX64V3Clmul.Bus.TableSumcheckProve.jumpTargets [3879, 4043, 5641] (laneT h).i (laneT h).S =
    some [⟨[(.not (.cmp .eq .W64 (.ptr 1 192) (.var 35)), true)], S, .at 3879⟩, ⟨[(.not (.cmp .eq .W64 (.ptr 1 192) (.var 35)), false)], S, .at 4043⟩]
  out : vecOut (laneT h) S laneE (laneOut h) = true
  leaf : BindLeaf [(1, 192)] S 8 laneL [(1, 0, 192)] = true
  r10 : S.reg .r10 = some (.ptr 1 192)
  vregs : S.vreg .mm0 = some [.var 29, .var 30] ∧ S.vreg .mm1 = some [.var 31, .var 32] ∧ S.vreg .mm2 = some [.var 33, .var 34]
  le : h ≤ 4

theorem walk2 : LaneWalk 2 wLane2.S0 := ⟨wLane2, lane2_terms, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩
theorem walk4 : LaneWalk 4 wLane4.S0 := ⟨wLane4, lane4_terms, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

section
variable [Host] {c : TCall} {k r i : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m m0 : MachineData} {X : State} {v : BitVec 64 × Nat}
  {T : Table} {n w j h : Nat} {S : SState} {s0 st : MachineState} {R : MachineState → Prop}

/-- A vector whose lower `h` lanes are folded with the `h` above them. -/
abbrev laneY (X : State) (rk : E) (h u l : Nat) : E := if l < h then X u l + rk * (X u l + X u (l + h)) else X u l

/-- The words of the frame that the loop reads. -/
def LaneWords (c : TCall) (h : Nat) (a : BitVec 64) (w : Nat) (m : MachineData) : Prop := FW c m 152 h ∧ FW c m 544 (8 - h) ∧ FW c m 896 (24 * h) ∧ FW c m 1120 (a + BitVec.ofNat 64 (192 * w)).toNat

/-- **One vector is folded.** -/
theorem lane_turn (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (hW : LaneWalk h S) (h0 : Held c r i n T σ' lines P d rk sp bytes pv m0) (hb : (bufOf P i).state = some v) (hX : T.state = some X) (hN : w ≤ v.2) (hj : j < w)
    (hF : LaneWords c h v.1 w m0) (G : Going c laneL σ' lines P pv i v.1 w X (laneY X rk h) m0 j st.data) (hc : Chal rk st.data) (g : reg st.data .r10 = off v.1 (192 * j)) (hpc : st.pc = Host.addrOf (k + 3879)) (hr : Reaches s0 st)
    (cont : ∀ st', Reaches s0 st' → Going c laneL σ' lines P pv i v.1 w X (laneY X rk h) m0 (j + 1) st'.data → Chal rk st'.data → reg st'.data .r10 = off v.1 (192 * (j + 1)) →
      (j + 1 < w → st'.pc = Host.addrOf (k + 3879)) → (¬ j + 1 < w → st'.pc = Host.addrOf (k + 4043)) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨a1, a2, a3, -, -, -⟩, -, hv⟩ := h0.vecs he H hb hX
  obtain ⟨-, e1, t1, -⟩ := hv j (by omega)
  have hk := G.kept
  have hblk := (h0.state_seen he H hb (by omega)).1
  have s1 : Seen c.S c.m0 st.data.dmem (off v.1 (192 * j), 192) := (own_seen H hk hblk).part (o := 192 * j) (k := 192) (by simp only; omega) (by decide)
  obtain ⟨n1, ⟨n2, n3⟩, n4⟩ := Eval.nib_word he H hk
  have hro : (addrOf ".LCPI336_5", 16) ∈ inputs c ++ consts := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨(".LCPI336_5", reduceNibbles), by simp [tableRodata, tableConsts], rfl⟩))))
  have hap : Apart (addrOf ".LCPI336_5") 16 (off v.1 (192 * j)) 192 := by
    have := he.ro_own H hk hro (Nat.succ_pos 15) hblk
    unfold Apart at this ⊢
    rw [e1]
    simp only at this
    omega
  let K := F192.ofE rk
  let E0 : BitVec 64 := v.1 + BitVec.ofNat 64 (192 * w)
  let vs : List (BitVec 64) := [0, 0, 0, 0, 0, 0, 0, off v.1 (192 * j), 0, addrOf ".LCPI336_5", K.c0, K.c1, K.c2, K.c0 ^^^ K.c1, K.c0 ^^^ K.c2, K.c1 ^^^ K.c2, E0]
  have hrs : (laneT h).regions (gh c vs) = frameReg c.m0 :: [(off v.1 (192 * j), 192), (addrOf ".LCPI336_5", 16)] := rfl
  have hsep : SepRo (laneT h).ro 1 [(off v.1 (192 * j), 192), (addrOf ".LCPI336_5", 16)] := ⟨⟨.inr hap.symm, trivial⟩, trivial, trivial⟩
  have hr2 : ∀ x ∈ [(off v.1 (192 * j), 192), (addrOf ".LCPI336_5", 16)], Seen c.S c.m0 st.data.dmem x := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  have hwf := tmpl_wf (st := st) (k := k) H hk hrs hr2 hsep
  have cW : RegionsIn [(1, 192)] P i (P.blocks c.a.n ++ pv.block 1) ((laneT h).regions (gh c vs)) := fun p hp ↦ by
    rw [List.mem_singleton.mp hp]
    refine ⟨Nat.one_ne_zero, fun b n hb ↦ ?_⟩
    rw [hrs] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact ⟨Nat.le_refl _, t1⟩
  have x1 := G.vecs j (by omega)
  rw [ite_eq_right (by omega)] at x1
  obtain ⟨f, f1, f2⟩ := x8At_iff.mp x1
  let el : Nat → F192 := fun x ↦ if x < 8 then f x else K
  have ea : ∀ l < 8, el l = f l := fun l hl ↦ ite_eq_left hl
  have tab : ∀ p ∈ laneE, p.1.eval ((laneT h).envAt k (gh c vs) st.data) = den (limbN el) p.2 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact vecE_ok hwf (r := 1) rfl f1 ea p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (den_one _ _).symm | (refine Eq.trans ?_ (den_two _ _ _).symm; rfl)
  have fr := G.touch.frame
  have fin : ∀ (st1 : MachineState), Match ((laneT h).envAt k (gh c vs) st.data) S st1.data → Reaches s0 st1 → KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st1.data →
      Touch c laneL P pv i st.data st1.data → (∀ q, ¬ scratchRet c.m0 c.S q → (∀ p ∈ [(1, 0, 192)], ∀ b n, ((laneT h).regions (gh c vs))[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) →
        st1.data.dmem.get? q = st.data.dmem.get? q) → (j + 1 < w → st1.pc = Host.addrOf (k + 3879)) → (¬ j + 1 < w → st1.pc = Host.addrOf (k + 4043)) → Eventually (step1 Host.exe) R st1 := by
    intro st1 hM r1 k1 t1 same p1 p2
    refine cont st1 r1 (G.step he H h0 hb hX hj hN k1 t1 (fun q hq hx ↦ same q hq fun p hp b n hb ↦ ?_) ?_) ?_ ?_ p1 p2
    · rw [List.mem_singleton.mp hp] at hb ⊢
      rw [hrs] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [inRange_iff s1.noWrap] at hx
      simpa using hx
    · have hle := hW.le
      refine x8_congr (leaf_vec hM tab (r := 1) hW.out rfl (f := fun l ↦ if l < h then (f l).add (ProverAsm.FieldE.mul ((f l).add (f (h + l))) K) else f l) fun l hl q hq ↦ ?_) fun l hl ↦ ?_
      · unfold laneOut
        split
        · rw [den_fold _ _ _ _ hq, ea l hl, ea (h + l) (by omega)]
          rfl
        · rw [den_one, ← ea l hl]
          unfold limbN
          rw [show (3 * l + q) / 3 = l by omega, show (3 * l + q) % 3 = q by omega]
      · show _ = if l < h then _ else _
        split
        · simp only [toE_add, toE_mul, f2 l hl, f2 (h + l) (by omega)]
          rw [Nat.add_comm h l, mul_comm]
          rfl
        · exact f2 l hl
    · obtain ⟨v0, v1, v2⟩ := hW.vregs
      exact ⟨(vec_two rfl rfl).mp (hM.vregs _ _ v0), (vec_two rfl rfl).mp (hM.vregs _ _ v1), (vec_two rfl rfl).mp (hM.vregs _ _ v2)⟩
    · refine (hM.regs _ _ hW.r10).trans ?_
      show off v.1 (192 * j) + BitVec.ofNat 64 192 = _
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
  have cnd : (SBool.not (.cmp .eq .W64 (.ptr 1 192) (.var 35))).eval ((laneT h).envAt k (gh c vs) st.data) = decide (j + 1 < w) := by
    show (!CmpOp.eq.apply .W64 (off v.1 (192 * j) + BitVec.ofNat 64 192) E0) = _
    rw [eq64, off, BitVec.add_assoc, ← BitVec.ofNat_add, ← decide_not]
    refine decide_eq_decide.mpr ⟨fun hx ↦ Nat.lt_of_le_of_ne hj fun e ↦ hx ?_, fun hx e ↦ ?_⟩
    · show _ = v.1 + BitVec.ofNat 64 (192 * w)
      rw [← e]
      rfl
    · have := congrArg BitVec.toNat (add_left_cancel e)
      rw [ofNat_word (by omega), ofNat_word (by omega)] at this
      omega
  have fw8 : ∀ {o q : Nat}, clear laneL o = true → o + 8 ≤ 3840 → FW c m0 o q → ByteWord st.data.dmem (((laneT h).envAt k (gh c vs) st.data).base 0 + BitVec.ofNat 64 (o + 8)) 8 (BitVec.ofNat 64 q) := fun h1 h2 h3 ↦
    frame_in H hrs (.ofNat (fr.word h1 h2 h3))
  refine bind_walk [(1, 192)] H rfl hk (G.touch.rbp.trans h0.rounds.body.rbp) hp hW.run hrs ⟨s1, n1, trivial⟩ hsep cW hpc rfl ⟨g.trans (add_ofInt_zero _).symm, trivial⟩
    ⟨n2, n3, fw8 (by decide) (by decide) hF.1, fw8 (by decide) (by decide) hF.2.1, fw8 (by decide) (by decide) hF.2.2.1, frame_in H hrs (.of (fr.word (by decide) (by decide) hF.2.2.2) rfl), trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) ⟨trivial, trivial, trivial⟩ hr
    ⟨⟨8, laneL, [(1, 0, 192)], depth c.m0, hW.leaf, by omega, fun st1 hl r1 k1 t1 same ↦ fin st1 hl.1 r1 k1 t1 same (fun _ ↦ hl.2.2) fun hn ↦ absurd (of_decide_eq_true (cnd.symm.trans hl.2.1.1)) hn⟩,
      ⟨8, laneL, [(1, 0, 192)], depth c.m0, hW.leaf, by omega, fun st1 hl r1 k1 t1 same ↦ fin st1 hl.1 r1 k1 t1 same (fun hn ↦ absurd hn (of_decide_eq_false (cnd.symm.trans hl.2.1.1))) fun _ ↦ hl.2.2⟩, trivial⟩
  · have hp : p ∈ [(RegMm.mm0, [Sym.var 29, Sym.var 30]), (.mm1, [.var 31, .var 32]), (.mm2, [.var 33, .var 34])] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (vec_two rfl rfl).mpr hc.mm0
    · exact (vec_two rfl rfl).mpr hc.mm1
    · exact (vec_two rfl rfl).mpr hc.mm2
  · have hp : p ∈ [alignFact 1 32, alignFact 2 16] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact align_ok (e := 5) rfl (by decide) (by show (off v.1 (192 * j)).toNat % 32 = 0; rw [e1]; omega)
    · exact align_ok (e := 4) rfl (by decide) n4

/-- **All vectors are folded.** -/
theorem lane_loop (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (hW : LaneWalk h S) (h0 : Held c r i n T σ' lines P d rk sp bytes pv m0) (hb : (bufOf P i).state = some v) (hX : T.state = some X) (hN : w ≤ v.2)
    (hF : LaneWords c h v.1 w m0)
    (cont : ∀ st', Reaches s0 st' → Going c laneL σ' lines P pv i v.1 w X (laneY X rk h) m0 w st'.data → st'.pc = Host.addrOf (k + 4043) → Eventually (step1 Host.exe) R st') :
    ∀ (e j : Nat) (st : MachineState), j + e + 1 = w → Going c laneL σ' lines P pv i v.1 w X (laneY X rk h) m0 j st.data → Chal rk st.data → reg st.data .r10 = off v.1 (192 * j) →
      st.pc = Host.addrOf (k + 3879) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | 0, j, st, hw, G, hc, g, hpc, hr => lane_turn he H hp hW h0 hb hX hN (by omega) hF G hc g hpc hr fun st' r1 h1 _ _ _ p2 ↦ by
    have e : j + 1 = w := by omega
    exact cont st' r1 (e ▸ h1) (p2 (by omega))
  | e + 1, j, st, hw, G, hc, g, hpc, hr => lane_turn he H hp hW h0 hb hX hN (by omega) hF G hc g hpc hr fun st' r1 h1 c1 g1 p1 _ ↦
    lane_loop he H hp hW h0 hb hX hN hF cont e (j + 1) st' (by omega) h1 c1 g1 (p1 (by omega)) r1

omit [Host] in
/-- The bytes of a 32-bit word that came from a register. -/
theorem low_byte (x : BitVec 64) {y : BitVec 64} (h : y.setWidth 32 = x.setWidth 32) : y.setWidth 8 = x.setWidth 8 := by
  have := congrArg (BitVec.setWidth 8) h
  simpa using this

/-- **The fold of four or eight rows.** -/
public theorem lane (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 3853 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ varAt c.a r < 3) (At k 4135 fun m ↦ ∃ X v, SmallAt c r i X v σ' lines P d rk sp bytes pv m) := by
  rintro m ⟨h, hm⟩
  have H : HomeC c := he.home hS
  have hk := h.held.keptC H
  have hi := h.held.lt
  have hpos := h.pos
  obtain ⟨X, hX⟩ := (he.active h.held.words.lt h.held.run hi).2.2 h.active
  obtain ⟨v, hb⟩ := h.held.buffer he (X := X) hX
  let w := (tabOf c.a r i d).form.width
  have hw0 : 0 < w := by show 0 < 1 + 2 * _; omega
  have hpow : 2 ^ varAt c.a r = 2 ∨ 2 ^ varAt c.a r = 4 := by
    have : varAt c.a r = 1 ∨ varAt c.a r = 2 := by omega
    rcases this with e | e <;> rw [e] <;> decide
  have hV : stateVecs w (rowsAt c.a r) = w := by
    unfold stateVecs rowsAt
    rw [Nat.pow_succ, show max 1 (2 ^ varAt c.a r * 2 / 8) = 1 by rcases hpow with e | e <;> rw [e] <;> decide, Nat.one_mul]
  have hV' : stateVecs w (rowsAt c.a (r + 1)) = w := by
    have : varAt c.a (r + 1) + 1 = varAt c.a r := by unfold varAt at hpos ⊢; omega
    unfold stateVecs rowsAt
    rw [this, show max 1 (2 ^ varAt c.a r / 8) = 1 by rcases hpow with e | e <;> rw [e] <;> decide, Nat.one_mul]
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, -, -⟩ := h.held.vecs he H hb (X := X) hX
  change stateVecs w _ ≤ _ at a1
  change UsizeAt _ _ (stateVecs w _) at a5
  rw [hV] at a1 a5
  obtain ⟨s1, s2⟩ := h.held.rec_seen H
  have gz : ∀ o j : Nat, gf c.m0 o + BitVec.ofNat 64 j = gf c.m0 (o + j) := fun o j ↦ (gf_add c.m0 o j).symm
  obtain ⟨c0, c1, c2⟩ := h.chal
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), v.1, BitVec.ofNat 64 w, P.eqr.1, BitVec.ofNat 64 (2 ^ varAt c.a r / 2), reg m .r13, (F192.ofE rk).c0, (F192.ofE rk).c1, (F192.ofE rk).c2]
  have hrs : oneHeadT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224)] := rfl
  refine table_walk (st := ⟨m, _⟩) H hk h.held.rounds.body.rbp hp wOneHead hrs ⟨s1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.regs.r14, h.regs.r12, h.r8, h.r9, rfl, h.regs.r15.trans (add_ofInt_zero _).symm, trivial⟩
    ⟨.of (ProverAsm.Bus.X64.wordAt_of_usizeAt a4) rfl, .ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt a5), frame_in H hrs (.of c0 rfl), frame_in H hrs (.of (gz 976 8 ▸ c1) rfl), frame_in H hrs (.of (gz 976 16 ▸ c2) rfl), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (bs := [(976, 16)]) rfl (by decide) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, oneL, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 t1 ↦ ?_⟩, trivial⟩
  · exfalso
    have ec : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 w)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [zero64, decide_eq_true_eq] at ec
    have := congrArg BitVec.toNat ec
    rw [ofNat_word (by omega)] at this
    change w = 0 at this
    omega
  have h1 := h.held.stay he H t1 k1 (by decide)
  obtain ⟨-, vec, hv⟩ := h1.vecs he H hb (X := X) hX
  change ∀ u < stateVecs w _, _ at vec
  rw [hV] at vec
  have hreg : (oneHeadT.regions (gh c vs))[0]? = some (frameReg c.m0) := by rw [hrs]; rfl
  have wd : ∀ (o : Nat) (x : Sym), hasWord oneHeadT wOneHead.S1 0 (o + 8) x = true → ProverAsm.Runtime.WordAt st1.data.dmem (gf c.m0 o) 8 (x.eval (oneHeadT.envAt k (gh c vs) m)).toNat := fun o x hx ↦ by
    have := leaf_word hl.1 hx hreg
    rwa [show (frameReg c.m0).1 + BitVec.ofNat 64 (o + 8) = gf c.m0 o from H.slot o] at this
  have w4 : ByteWord st1.data.dmem (gf c.m0 1088) 4 (UnOp.trunc.apply .W32 (reg m .r13)) := fun q hq ↦ by
    have hf : ∀ q < 4, findWrite 0 (1096 + q) (wOneHead.S1.mem ++ wOneHead.S1.known) = some (.un .trunc .W32 (.var 25), q) := by decide +kernel
    have := hl.1.withKnownMemory.mem 0 (frameReg c.m0).1 3848 rfl (1096 + q) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show (frameReg c.m0).1 + BitVec.ofNat 64 1096 = gf c.m0 1088 from H.slot 1088] at this
    rw [this]
    unfold memByte
    rw [hf q hq]
    rfl
  have hE : (Sym.bin .add .W64 (.var 21) (.bin .shl .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) (.lit 6))).eval (oneHeadT.envAt k (gh c vs) m) = v.1 + BitVec.ofNat 64 (192 * w) := by
    show BinOp.add.apply .W64 v.1 (BinOp.shl.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 w) (BinOp.mul.apply .W64 (BitVec.ofNat 64 w) 2#64)) 6#64) = _
    simp only [add64, mul64]
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, shl6]
    congr 2
    omega
  have hF : LaneWords c (2 ^ varAt c.a r) v.1 w st1.data := ⟨h1.words.half, h1.bind.lack, h1.bind.bytes, hE ▸ wd 1120 _ (by decide +kernel)⟩
  have hM := hl.1
  have hCh : Chal rk st1.data := ⟨(vec_two rfl rfl).mp (hM.vregs _ [.var 26, .var 27] (by decide +kernel)), (vec_two rfl ((eval_xr _ _ _).trans (BitVec.xor_comm _ _))).mp (hM.vregs _ [.var 28, .bin .xor .W64 (.var 27) (.var 26)] (by decide +kernel)),
    (vec_two ((eval_xr _ _ _).trans (BitVec.xor_comm _ _)) ((eval_xr _ _ _).trans (BitVec.xor_comm _ _))).mp (hM.vregs _ [.bin .xor .W64 (.var 28) (.var 26), .bin .xor .W64 (.var 28) (.var 27)] (by decide +kernel))⟩
  obtain ⟨S, hW⟩ : ∃ S, LaneWalk (2 ^ varAt c.a r) S := by
    rcases hpow with e | e <;> rw [e]
    · exact ⟨_, walk2⟩
    · exact ⟨_, walk4⟩
  refine lane_loop (s0 := ⟨m, Host.addrOf (k + 3853)⟩) (w := w) he H hp hW h1 hb (X := X) hX a1 hF ?_ (w - 1) 0 st1 (by omega)
    ⟨k1, ⟨rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl, fun u hu ↦ by rw [ite_eq_right (Nat.not_lt_zero u)]; exact vec u hu⟩ hCh
    ((hM.regs _ (.var 21) (by decide +kernel)).trans (BitVec.add_zero _).symm) hl.2.2 r1
  -- After the loop: the registers from the frame.
  intro st2 r2 G pc2
  have hh2 := G.kept
  have fr := G.touch.frame
  let vs2 : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), v.1, BitVec.ofNat 64 w, P.eqr.1, BitVec.ofNat 64 (2 ^ varAt c.a r / 2), UnOp.trunc.apply .W32 (reg m .r13)]
  have hrs2 : laneEndT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
  have bk : ∀ (o : Nat) (x : Sym) (y : BitVec 64), hasWord oneHeadT wOneHead.S1 0 (o + 8) x = true → x.eval (oneHeadT.envAt k (gh c vs) m) = y → clear laneL o = true → o + 8 ≤ 3840 →
      ByteWord st2.data.dmem ((laneEndT.envAt k (gh c vs2) st2.data).base 0 + BitVec.ofNat 64 (o + 8)) 8 y := fun o x y h1 h2 h3 h4 ↦ frame_in H hrs2 (.of (fr.word h3 h4 (wd o x h1)) (h2 ▸ rfl))
  refine table_walk H hh2 (G.touch.rbp.trans h1.rounds.body.rbp) hp wLaneEnd hrs2 trivial trivial pc2 rfl trivial
    ⟨bk 320 (.ptr 1 0) _ (by decide +kernel) (add_ofInt_zero _) (by decide) (by decide), bk 1312 (.var 20) _ (by decide +kernel) rfl (by decide) (by decide), bk 1408 (.var 21) _ (by decide +kernel) rfl (by decide) (by decide),
      bk 2144 (.var 22) _ (by decide +kernel) rfl (by decide) (by decide), bk 1440 (.var 23) _ (by decide +kernel) rfl (by decide) (by decide), bk 1024 (.var 24) _ (by decide +kernel) rfl (by decide) (by decide), ?_, trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial⟩ r2 ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 t3 ↦ .done _ (.inl ⟨hl3.2.2, X, v, ?_⟩)⟩, trivial⟩
  · show ByteWord st2.data.dmem ((laneEndT.envAt k (gh c vs2) st2.data).base 0 + BitVec.ofNat 64 (1088 + 8)) 4 _
    refine frame_in H hrs2 fun q hq ↦ ?_
    exact (fr.byte (o := 1088) (n := 4) (by decide) (by decide) hq).trans (w4 q hq)
  have rg3 := fun {q : Reg64} {x : Sym} (hx : wLaneEnd.S0.reg q = some x) ↦ hl3.1.regs q x hx
  have t3' : Touch c [] P pv i st2.data st3.data := .of_stay t3 fun _ h ↦ h
  refine ⟨?_, ⟨rg3 (x := .lit 10293942005418276) (by decide +kernel), rg3 (x := .var 19) (by decide +kernel), rg3 (x := .var 20) (by decide +kernel)⟩, h.pos, h.active, hX, by omega, hb,
    rg3 (x := .var 21) (by decide +kernel), rg3 (x := .var 22) (by decide +kernel), rg3 (x := .var 23) (by decide +kernel), rg3 (x := .var 24) (by decide +kernel), ?_⟩
  · have hrc : ∀ o n, o + n ≤ tableBytes → Same st1.data.dmem st3.data.dmem (off (recOf P i) o) n := fun o n ho ↦ by
      have h3 : Same st2.data.dmem st3.data.dmem (recOf P i) tableBytes := Same.of_range fun q hq ↦ by
        obtain ⟨b, hb, hx⟩ := ((h1.rec_seen H).2 q hq).2
        exact t3.blocks b hb q hx
      exact Same.part (fun t ht ↦ (h3 t ht).trans (G.rcd t ht)) o n ho
    refine h1.folded he H hb hX (G.touch.trans t3') k3 (fun o n ho _ ↦ hrc o n ho) ?_ ?_ (fun u hu ↦ ?_)
    · have h5 := (h1.vecs he H hb (X := X) hX).1.2.2.2.2.1
      change UsizeAt _ _ (stateVecs w _) at h5
      show UsizeAt _ _ (stateVecs w _)
      rw [hV'] 
      rw [hV] at h5
      exact usize_keep h5 (hrc 168 8 (by decide))
    · show stateVecs w _ ≤ stateVecs w _
      rw [hV, hV']
    · change u < stateVecs w _ at hu
      rw [hV'] at hu
      obtain ⟨-, e5, s6, -⟩ := hv u (by omega)
      have hx := G.vecs u hu
      rw [ite_eq_left hu] at hx
      refine x8_congr (x8_keep hx (Same.of_range fun q hq ↦ ?_)) fun l hl ↦ ?_
      · obtain ⟨b, hb, hx⟩ := (s6 q hq).2
        exact t3.blocks b hb q hx
      · have e16 : 2 ^ varAt c.a r < 16 := by omega
        have e8 : ¬ 2 ^ varAt c.a r = 8 := by omega
        simp only [foldOf, foldAndMessage, foldSmall, e16, e8, ite_true, ite_false]
  · rw [← h.one]
    refine low_byte _ ?_
    rw [show reg st3.data .r13 = (Sym.un (.bytes 0 4) .W64 (.var 25)).eval (laneEndT.envAt k (gh c vs2) st2.data) from rg3 (by decide +kernel)]
    show BitVec.setWidth 32 ((UnOp.bytes 0 4).apply .W64 (UnOp.trunc.apply .W32 (reg m .r13))) = _
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.apply, ext, low, Width.bits, Sym.bytesOf]

end

#guard_axioms lane_turn
#guard_axioms lane

end ProverAsm.Bus.X64.Table.Prove.Bind
