import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.PubPoint
import ProverAsm.Model.Witness.Columns.Facts
import ProverAsm.Heavy

/-!
# The claims' offsets in the stack

`slot_loop`: 6367 to 6286, the loop over the claims: each claim's column becomes the offset `F` of its placement. A column with a block of its own has it in its placement; one in a slot of `q_keccak` has it from that column's placement, the slot and the length of its point.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverAsm.Contract.Bus.Balance
open ProverAsm.Statement.Bus (EsAt VecEAt)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf inRange_lt' clear)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 2000

theorem shl_nat {x n : Nat} (hn : n < 64) : BinOp.shl.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (x * 2 ^ n) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 _ <<< shiftCount .W64 (BitVec.ofNat 64 n)) = _
  rw [(by decide +kernel : ∀ n < 64, shiftCount .W64 (BitVec.ofNat 64 n) = n) n hn]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.setWidth_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- **A claim with another number for its column**, the other bytes as they were. -/
theorem item_col {d d' : DataMem} {own : List (BitVec 64 × Nat)} {a : BitVec 64} {c : ColumnClaim} {n : Nat} (h : ColumnClaimAt d a c ∧ VecHeld own d a c.point) (hs : OwnSame own d d') (hb : ∀ i < 56, i < 24 ∨ 32 ≤ i → d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hc : UsizeAt d' (off a 24) n) : ColumnClaimAt d' a { c with column := n } ∧ VecHeld own d' a c.point := by
  obtain ⟨⟨-, -, c3⟩, p, ⟨⟨cap, v1, v2, v3, v4⟩, e⟩, hh⟩ := h
  have part : ∀ {o n : Nat}, o + n ≤ 56 → o + n ≤ 24 ∨ 32 ≤ o → ∀ i < n, d'.get? (off a o + BitVec.ofNat 64 i) = d.get? (off a o + BitVec.ofNat 64 i) := fun ho ho' i hi ↦ by rw [off_add]; exact hb _ (by omega) (by omega)
  have V : VecEAt d' a p c.point := ⟨⟨cap, usize_move v1 fun i hi ↦ hb i (by omega) (by omega), usize_move v2 (part (by omega) (by omega)), usize_move v3 (part (by omega) (by omega)), v4⟩, ProverAsm.Bus.X64.Sret.esAt_congr e (held_same hh hs)⟩
  refine ⟨⟨⟨p, V⟩, hc, fun i hi ↦ ?_⟩, p, V, hh⟩
  have h24 : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
  exact (part (o := 32) (n := 24) (by omega) (by omega) i h24).trans (c3 i hi)

/-- **The first `i` of the claims `cs` at `cb` have their offsets `F`**, the others their columns. -/
def SlotItems (own : List (BitVec 64 × Nat)) (d : DataMem) (cb : BitVec 64) (cs : List ColumnClaim) (F : ColumnClaim → Nat) (i : Nat) : Prop :=
  ∀ j (h : j < cs.length), ColumnClaimAt d (cb + BitVec.ofNat 64 (56 * j)) (if j < i then { cs[j] with column := F cs[j] } else cs[j]) ∧ VecHeld own d (cb + BitVec.ofNat 64 (56 * j)) cs[j].point

/-- Column `c`'s placement in the table at `pl`, with the index `x`. -/
def PlaceAt (d : DataMem) (pl : BitVec 64) (c x : Nat) : Prop := ProverAsm.Runtime.WordAt d (pl + BitVec.ofNat 64 (24 * c)) 8 1 ∧ ProverAsm.Runtime.WordAt d (pl + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 16) 8 x

/-- **What the loop needs of a claim**: the offset `F` is that of its column's placement, or that of its slot in `q_keccak`, which starts at `qi`. -/
def SlotOk (d : DataMem) (pl : BitVec 64) (qi : Nat) (F : ColumnClaim → Nat) (c : ColumnClaim) : Prop :=
  c.point.length < 64 ∧ F c < 2 ^ 64 ∧ c.column < 210 ∧ ((∃ s, keccakSlot c.column = some s ∧ F c = qi + s * 2 ^ c.point.length) ∨ keccakSlot c.column = none ∧ PlaceAt d pl c.column (F c))

/-- **The registers of the loop**, before claim `i` of `N`. -/
structure SlotRegs (cap cb e pl : BitVec 64) (N i : Nat) (m : MachineData) : Prop where
  rax : reg m .rax = cap
  r12 : reg m .r12 = cb
  rdx : reg m .rdx = e
  r15 : reg m .r15 = BitVec.ofNat 64 ncol
  rcx : reg m .rcx = BitVec.ofNat 64 (56 * (N - i))
  r14 : reg m .r14 = pl
  rbx : reg m .rbx = cb + BitVec.ofNat 64 (56 * i)

/-- The claim's first three words in registers. -/
structure HeadRegs (d : DataMem) (a cw q : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  rbp : reg m .rbp = cw
  r13 : reg m .r13 = q
  rsi : reg m .rsi = BitVec.ofNat 64 n
  w0 : ProverAsm.Runtime.WordAt d a 8 cw.toNat
  w1 : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 8) 8 q.toNat
  w2 : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 16) 8 (BitVec.ofNat 64 n).toNat

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own kp : List (BitVec 64 × Nat)} {k i j z zp qi : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {d0 : DataMem} {cap cb e pl cw q : BitVec 64} {cs : List ColumnClaim} {F : ColumnClaim → Nat}

/-- **The run is at directive `j`, before claim `i`.** -/
structure SlotAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (k : Nat) (s0 : MachineState) (d0 : DataMem)
    (own kp : List (BitVec 64 × Nat)) (σ' : RtState) (cap cb e pl : BitVec 64) (cs : List ColumnClaim) (F : ColumnClaim → Nat) (j i : Nat) (st : MachineState) : Prop where
  here : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 pubL d0 j own kp σ' st
  items : SlotItems kp st.data.dmem cb cs F i
  regs : SlotRegs cap cb e pl cs.length i st.data

local notation "SlotAt'" => SlotAt rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 own kp σ' cap cb e pl cs F

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hk : ∀ c ∈ kp, c ∈ own) (hcb : (cb, z) ∈ own) (hnk : (cb, z) ∉ kp) (hz : 56 * cs.length ≤ z)
include H hk hcb hnk hz

/-- **After the claim's four words are written**, with the offset for the column. -/
theorem slot_written (h : SlotAt' j i st) (hi : i < cs.length) {n : Nat} (r : HeadRegs st.data.dmem (cb + BitVec.ofNat 64 (56 * i)) cw q n st.data) (hF : F cs[i] < 2 ^ 64)
    (off : ∀ x, ¬ scratchRet m0 S x → ¬ InRange (cb + BitVec.ofNat 64 (56 * i)) 32 x → st'.data.dmem.get? x = st.data.dmem.get? x)
    (y0 : ProverAsm.Runtime.WordAt st'.data.dmem (cb + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 0) 8 cw.toNat) (y1 : ProverAsm.Runtime.WordAt st'.data.dmem (cb + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 8) 8 q.toNat)
    (y2 : ProverAsm.Runtime.WordAt st'.data.dmem (cb + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 16) 8 (BitVec.ofNat 64 n).toNat) (y3 : ProverAsm.Runtime.WordAt st'.data.dmem (cb + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 24) 8 (F cs[i])) :
    OwnSame kp st.data.dmem st'.data.dmem ∧ SlotItems kp st'.data.dmem cb cs F (i + 1) := by
  have K := h.here.kept
  obtain ⟨-, hw, -, -, -, hw2⟩ := own_live K hcb
  have hw2 : cb.toNat + z < 2 ^ 64 := hw2
  obtain ⟨sw, sin⟩ := inRange_part (o := 56 * i) (n := 32) hw (by simp only; omega) (by decide)
  have sw : NoWrap (cb + BitVec.ofNat 64 (56 * i)) 32 := sw
  have o : OwnSame kp st.data.dmem st'.data.dmem := fun x hx y hy ↦ off y (K.own_stk H (hk x hx) hy) fun hz ↦ hnk (own_eq K (hk x hx) hcb hy (sin y hz) ▸ hx)
  have byte : ∀ {l}, l < 56 * cs.length → ¬ (56 * i ≤ l ∧ l < 56 * i + 32) → st'.data.dmem.get? (cb + BitVec.ofNat 64 l) = st.data.dmem.get? (cb + BitVec.ofNat 64 l) := fun {l} hl hn ↦ off _ (K.own_stk H hcb (inRange_lt' (by simp only; omega))) fun hx ↦ by
    have := (inRange_iff sw).mp hx
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  have add : ∀ a b, cb + BitVec.ofNat 64 a + BitVec.ofNat 64 b = cb + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨o, fun l hl ↦ ?_⟩
  have it := h.items l hl
  by_cases e : l = i
  · subst e
    rw [ite_eq_right (Nat.lt_irrefl _)] at it
    rw [ite_eq_left (Nat.lt_succ_self _)]
    have same : ∀ {o v : Nat}, ProverAsm.Runtime.WordAt st.data.dmem (cb + BitVec.ofNat 64 (56 * l) + BitVec.ofNat 64 o) 8 v → ProverAsm.Runtime.WordAt st'.data.dmem (cb + BitVec.ofNat 64 (56 * l) + BitVec.ofNat 64 o) 8 v → ∀ b < 8,
        st'.data.dmem.get? (cb + BitVec.ofNat 64 (56 * l) + BitVec.ofNat 64 (o + b)) = st.data.dmem.get? (cb + BitVec.ofNat 64 (56 * l) + BitVec.ofNat 64 (o + b)) := fun {o v} h1 h2 b hb ↦ by
      have := (h2.byte hb).trans (h1.byte hb).symm
      rwa [BitVec.add_assoc (cb + _), ← BitVec.ofNat_add] at this
    refine item_col it o (fun b hb hb' ↦ ?_) (ProverAsm.Bus.X64.usizeAt_of_wordAt y3 hF)
    obtain h1 | h1 | h1 | h1 : b < 8 ∨ 8 ≤ b ∧ b < 16 ∨ 16 ≤ b ∧ b < 24 ∨ 32 ≤ b := by omega
    · have := same (o := 0) (by rw [BitVec.add_zero]; exact r.w0) y0 b h1
      rwa [Nat.zero_add] at this
    · have := same r.w1 y1 (b - 8) (by omega)
      rwa [show 8 + (b - 8) = b by omega] at this
    · have := same r.w2 y2 (b - 16) (by omega)
      rwa [show 16 + (b - 16) = b by omega] at this
    · rw [add]
      exact byte (by omega) (by omega)
  · have e1 : (if l < i + 1 then { cs[l] with column := F cs[l] } else cs[l]) = if l < i then { cs[l] with column := F cs[l] } else cs[l] := by
      by_cases h1 : l < i
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    rw [e1]
    have hp : (if l < i then { cs[l] with column := F cs[l] } else cs[l]).point = cs[l].point := by split_ifs <;> rfl
    have := item_move (b := cb + BitVec.ofNat 64 (56 * l)) (by rw [hp]; exact it) (fun _ h ↦ h) o fun b hb ↦ by rw [add]; exact byte (by omega) (by omega)
    rwa [hp] at this

/-- **After code that writes nothing.** -/
theorem SlotAt.leaf (h : SlotAt' j i st) {j' : Nat} {rs : List (BitVec 64 × Nat)} {E : Env} {conds : List (SBool × Bool)} {regs : List (Reg64 × Sym)} {words : List Write}
    (G : Got S m0 rs E k (BusTables.here j' conds regs words []) st.data.dmem s0 st') (K : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data) (r : SlotRegs cap cb e pl cs.length i st'.data) :
    SlotAt' j' i st' ∧ OwnSame own st.data.dmem st'.data.dmem := by
  have o : OwnSame own st.data.dmem st'.data.dmem := Got.held H h.here.kept G rfl
  refine ⟨⟨⟨G.pc, K, frSame_add h.here.frame G.frame rfl, h.here.same.trans (o.sub hk), G.reach⟩, fun l hl ↦ ?_, r⟩, o⟩
  have hp : (if l < i then { cs[l] with column := F cs[l] } else cs[l]).point = cs[l].point := by split_ifs <;> rfl
  have := item_move (b := cb + BitVec.ofNat 64 (56 * l)) (by rw [hp]; exact h.items l hl) (fun _ h ↦ h) (o.sub hk) fun b hb ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact o _ hcb _ (inRange_lt' (by simp only; omega))
  rwa [hp] at this

theorem HeadRegs.same (r : HeadRegs st.data.dmem (cb + BitVec.ofNat 64 (56 * i)) cw q j st'.data) (hi : i < cs.length) (o : OwnSame own st.data.dmem st'.data.dmem) : HeadRegs st'.data.dmem (cb + BitVec.ofNat 64 (56 * i)) cw q j st'.data := by
  have add : ∀ a b, cb + BitVec.ofNat 64 a + BitVec.ofNat 64 b = cb + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨r.rbp, r.r13, r.rsi, r.w0.of_agree fun b hb ↦ ?_, r.w1.of_agree fun b hb ↦ ?_, r.w2.of_agree fun b hb ↦ ?_⟩ <;> simp only [add] <;> exact o _ hcb _ (inRange_lt' (by simp only; omega))

variable (hpl : Placed peCode k) (hpm : (pl, zp) ∈ kp) (hzp : 24 * 210 ≤ zp) (h0 : 0 < cs.length) (hN : cs.length < 2 ^ 32)
include hpl hpm hzp h0 hN

set_option quotPrecheck false in
local notation "Next" => ((i + 1 = cs.length → ∀ s, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 pubL d0 6286 own kp σ' s → SlotItems kp s.data.dmem cb cs F (i + 1) → reg s.data .rax = cap → reg s.data .r12 = cb → reg s.data .rdx = e → Eventually (step1 Host.exe) R s) ∧
  (i + 1 < cs.length → ∀ s, SlotAt' 6367 (i + 1) s → Eventually (step1 Host.exe) R s))

omit hk hcb hnk hz hpm hzp H hpl h0 in
/-- The loop's count after a claim. -/
theorem slot_count (hi : i < cs.length) {E : Env} (h23 : (Sym.var 23).eval E = BitVec.ofNat 64 (56 * (cs.length - i))) :
    (ad (.lit 18446744073709551560) (.var 23)).eval E = BitVec.ofNat 64 (56 * (cs.length - (i + 1))) ∧ ∀ t, lastS.eval E = t → (t = true ↔ i + 1 = cs.length) := by
  have e1 : (ad (.lit 18446744073709551560) (.var 23)).eval E = BitVec.ofNat 64 (56 * (cs.length - (i + 1))) := by
    rw [ad_nat (x := 18446744073709551560) rfl h23]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨e1, fun t h ↦ ?_⟩
  rw [isE_nat (x := 56 * (cs.length - (i + 1))) (y := 0) h e1 rfl (by omega) (by decide)]
  omega

/-- **A column in a slot of `q_keccak`**: 6354 to the next claim. -/
theorem slot_keccak (h : SlotAt' 6354 i st) (hi : i < cs.length) {n s : Nat} (r : HeadRegs st.data.dmem (cb + BitVec.ofNat 64 (56 * i)) cw q n st.data) (r8 : reg st.data .r8 = BitVec.ofNat 64 s) (hn : n < 64) (hq : PlaceAt d0 pl 5 qi) (hF : F cs[i] = qi + s * 2 ^ n) (hF' : F cs[i] < 2 ^ 64)
    (next : Next) : Eventually (step1 Host.exe) R st := by
  have K := h.here.kept
  have hpo := hk _ hpm
  have hne : (cb, z) ≠ (pl, zp) := fun e ↦ hnk (e ▸ hpm)
  have se := (own_seen H K hcb).part (o := 56 * i) (k := 56) (by simp only; omega) (by decide)
  have sp := (own_seen H K hpo).part (o := 24 * 5) (k := 24) (by simp only; omega) (by decide)
  obtain ⟨-, hw, -, -, -, -⟩ := own_live K hcb
  obtain ⟨-, hw', -, -, -, -⟩ := own_live K hpo
  have ap : Apart (cb + BitVec.ofNat 64 (56 * i)) 56 (pl + BitVec.ofNat 64 (24 * 5)) 24 := Fragment.apart_of_disjoint (Nat.zero_lt_succ 55) (Nat.zero_lt_succ 23) se.noWrap sp.noWrap fun x hx hy ↦ hne (own_eq K hcb hpo ((inRange_part hw (by simp only; omega) (by decide)).2 x hx) ((inRange_part hw' (by simp only; omega) (by decide)).2 x hy))
  have pw : ∀ {o v : Nat}, o + 8 ≤ 24 → ProverAsm.Runtime.WordAt d0 (pl + BitVec.ofNat 64 (24 * 5) + BitVec.ofNat 64 o) 8 v → ProverAsm.Runtime.WordAt st.data.dmem (pl + BitVec.ofNat 64 (24 * 5) + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun b hb ↦ by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact h.here.same _ hpm _ (inRange_lt' (by simp only; omega))
  have hqi : qi < 2 ^ 64 := by omega
  have eqi : (BitVec.ofNat 64 qi).toNat = qi := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqi]
  refine go H hpl K okSlotC [cb + BitVec.ofNat 64 (56 * i), pl + BitVec.ofNat 64 (24 * 5), cap, cb, e, BitVec.ofNat 64 (56 * (cs.length - i)), pl, BitVec.ofNat 64 qi, 0, 0, 0, 0, cw, q, BitVec.ofNat 64 n, BitVec.ofNat 64 s] 32 rfl rfl h.here.pc
    (List.forall_mem_cons.mpr ⟨se, List.forall_mem_cons.mpr ⟨sp, fun _ h ↦ absurd h List.not_mem_nil⟩⟩) (List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact ap, List.pairwise_singleton _ _⟩)
    (.inr ⟨_, rfl, show 32 ≤ 56 by decide, fun x hx ↦ ⟨_, hcb, (inRange_part hw (by simp only; omega) (Nat.zero_lt_succ 55)).2 x hx⟩⟩) h.here.reach ⟨h.regs.rax, h.regs.r12, h.regs.rdx, h.regs.r15, h.regs.rcx, r.rbp, r.r13, r.rsi, h.regs.r14.trans ?_, reg_base h.regs.rbx rfl, r8, trivial⟩
    ⟨pw (by decide) (by rw [BitVec.add_zero]; exact hq.1), by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 qi).toNat; rw [eqi]; exact pw (by decide) hq.2, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, trivial⟩
  · show pl = pl + BitVec.ofNat 64 (24 * 5) + BitVec.ofInt 64 (-120)
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero pl).symm
  all_goals
    have eF : offS.eval (cSlotC.envAt k (ghosts m0 [cb + BitVec.ofNat 64 (56 * i), pl + BitVec.ofNat 64 (24 * 5), cap, cb, e, BitVec.ofNat 64 (56 * (cs.length - i)), pl, BitVec.ofNat 64 qi, 0, 0, 0, 0, cw, q, BitVec.ofNat 64 n, BitVec.ofNat 64 s]) st.data) = BitVec.ofNat 64 (F cs[i]) := by
      rw [hF]
      exact ad_nat rfl (shl_nat hn)
    have cnt := slot_count (i := i) hN hi (E := cSlotC.envAt k (ghosts m0 [cb + BitVec.ofNat 64 (56 * i), pl + BitVec.ofNat 64 (24 * 5), cap, cb, e, BitVec.ofNat 64 (56 * (cs.length - i)), pl, BitVec.ofNat 64 qi, 0, 0, 0, 0, cw, q, BitVec.ofNat 64 n, BitVec.ofNat 64 s]) st.data) rfl
    obtain ⟨y0, y1, y2, y3, -⟩ := G1.words
    rw [eF, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF'] at y3
    have offs : ∀ x, ¬ scratchRet m0 S x → ¬ InRange (cb + BitVec.ofNat 64 (56 * i)) 32 x → s1.data.dmem.get? x = st.data.dmem.get? x := fun x hx hn ↦ G1.off x hx fun p hp h1 b n' hbn hin ↦ by
      simp only [List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
      exact hn ((inRange_iff (inRange_part hw (by simp only; omega) (by decide)).1).mpr ⟨by have h5 := hin.1; rwa [Nat.add_zero] at h5, hin.2⟩)
    obtain ⟨o1, it⟩ := slot_written H hk hcb hnk hz h hi r hF' offs y0 y1 y2 y3
    have h1 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 pubL d0 _ own kp σ' s1 := ⟨G1.pc, K1, frSame_add h.here.frame G1.frame rfl, h.here.same.trans o1, G1.reach⟩
  · obtain ⟨b1, b2, b3, -⟩ := G1.regs
    exact next.1 ((cnt.2 _ G1.conds.1).mp rfl) s1 h1 it b1 b2 b3
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := G1.regs
    have hlt : i + 1 < cs.length := by have := (cnt.2 _ G1.conds.1).not.mp (by decide); omega
    refine next.2 hlt s1 ⟨h1, it, b1, b2, b3, b4, b5.trans cnt.1, b6.trans ?_, b7.trans ?_⟩
    · show pl + BitVec.ofNat 64 (24 * 5) + BitVec.ofInt 64 (-120) = pl
      rw [BitVec.add_assoc]
      exact BitVec.add_zero pl
    · show cb + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 56 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

/-- **A column with a block of its own**: 6374 to the next claim. -/
theorem slot_own (h : SlotAt' 6374 i st) (hi : i < cs.length) {n : Nat} (r : HeadRegs st.data.dmem (cb + BitVec.ofNat 64 (56 * i)) cw q n st.data) (rdi : reg st.data .rdi = BitVec.ofNat 64 cs[i].column) (hc : cs[i].column < 210) (hq : PlaceAt d0 pl cs[i].column (F cs[i])) (hF' : F cs[i] < 2 ^ 64)
    (next : Next) : Eventually (step1 Host.exe) R st := by
  have K := h.here.kept
  have hpo := hk _ hpm
  have hne : (cb, z) ≠ (pl, zp) := fun e ↦ hnk (e ▸ hpm)
  have se := (own_seen H K hcb).part (o := 56 * i) (k := 56) (by simp only; omega) (by decide)
  have sp := (own_seen H K hpo).part (o := 24 * cs[i].column) (k := 24) (by simp only; omega) (by decide)
  obtain ⟨-, hw, -, -, -, -⟩ := own_live K hcb
  obtain ⟨-, hw', -, -, -, -⟩ := own_live K hpo
  have ap : Apart (cb + BitVec.ofNat 64 (56 * i)) 56 (pl + BitVec.ofNat 64 (24 * cs[i].column)) 24 := Fragment.apart_of_disjoint (Nat.zero_lt_succ 55) (Nat.zero_lt_succ 23) se.noWrap sp.noWrap fun x hx hy ↦ hne (own_eq K hcb hpo ((inRange_part hw (by simp only; omega) (by decide)).2 x hx) ((inRange_part hw' (by simp only; omega) (by decide)).2 x hy))
  have pw : ∀ {o v : Nat}, o + 8 ≤ 24 → ProverAsm.Runtime.WordAt d0 (pl + BitVec.ofNat 64 (24 * cs[i].column) + BitVec.ofNat 64 o) 8 v → ProverAsm.Runtime.WordAt st.data.dmem (pl + BitVec.ofNat 64 (24 * cs[i].column) + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun b hb ↦ by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact h.here.same _ hpm _ (inRange_lt' (by simp only; omega))
  have eF : (BitVec.ofNat 64 (F cs[i])).toNat = F cs[i] := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF']
  refine go H hpl K okOwn [cb + BitVec.ofNat 64 (56 * i), pl + BitVec.ofNat 64 (24 * cs[i].column), cap, cb, e, BitVec.ofNat 64 (56 * (cs.length - i)), pl, BitVec.ofNat 64 (F cs[i]), 0, 0, 0, 0, cw, q, BitVec.ofNat 64 n, BitVec.ofNat 64 cs[i].column] 32 rfl rfl h.here.pc
    (List.forall_mem_cons.mpr ⟨se, List.forall_mem_cons.mpr ⟨sp, fun _ h ↦ absurd h List.not_mem_nil⟩⟩) (List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact ap, List.pairwise_singleton _ _⟩)
    (.inr ⟨_, rfl, show 32 ≤ 56 by decide, fun x hx ↦ ⟨_, hcb, (inRange_part hw (by simp only; omega) (Nat.zero_lt_succ 55)).2 x hx⟩⟩) h.here.reach ⟨h.regs.rax, h.regs.r12, h.regs.rdx, h.regs.r15, h.regs.rcx, r.rbp, r.r13, r.rsi, h.regs.r14, reg_base h.regs.rbx rfl, rdi, trivial⟩
    ⟨pw (by decide) (by rw [BitVec.add_zero]; exact hq.1), by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 (F cs[i])).toNat; rw [eF]; exact pw (by decide) hq.2, trivial⟩ rfl trivial ⟨?_, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial⟩ rfl
    ⟨fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, trivial⟩
  · refine (ad_eval _ _ _).trans ((congrArg (pl + ·) (?_ : _ = BitVec.ofNat 64 (24 * cs[i].column))).trans (BitVec.add_zero _).symm)
    rw [ml_nat (x := cs[i].column + cs[i].column * 2) (ad_nat rfl (ml_nat rfl))]
    congr 1
    omega
  · have := (ult_nat (x := cs[i].column) (y := ncol) (not_eval G1.conds.1) rfl rfl (by omega) (by decide)).not.mp (by decide)
    exact absurd hc this
  all_goals
    have cnt := slot_count (i := i) hN hi (E := cOwn.envAt k (ghosts m0 [cb + BitVec.ofNat 64 (56 * i), pl + BitVec.ofNat 64 (24 * cs[i].column), cap, cb, e, BitVec.ofNat 64 (56 * (cs.length - i)), pl, BitVec.ofNat 64 (F cs[i]), 0, 0, 0, 0, cw, q, BitVec.ofNat 64 n, BitVec.ofNat 64 cs[i].column]) st.data) rfl
    obtain ⟨y0, y1, y2, y3, -⟩ := G1.words
    replace y3 : ProverAsm.Runtime.WordAt s1.data.dmem (cb + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 24) 8 (BitVec.ofNat 64 (F cs[i])).toNat := y3
    rw [eF] at y3
    have offs : ∀ x, ¬ scratchRet m0 S x → ¬ InRange (cb + BitVec.ofNat 64 (56 * i)) 32 x → s1.data.dmem.get? x = st.data.dmem.get? x := fun x hx hn ↦ G1.off x hx fun p hp h1 b n' hbn hin ↦ by
      simp only [List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
      exact hn ((inRange_iff (inRange_part hw (by simp only; omega) (by decide)).1).mpr ⟨by have h5 := hin.1; rwa [Nat.add_zero] at h5, hin.2⟩)
    obtain ⟨o1, it⟩ := slot_written H hk hcb hnk hz h hi r hF' offs y0 y1 y2 y3
    have h1 : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 pubL d0 _ own kp σ' s1 := ⟨G1.pc, K1, frSame_add h.here.frame G1.frame rfl, h.here.same.trans o1, G1.reach⟩
  · obtain ⟨b1, b2, b3, -⟩ := G1.regs
    exact next.1 ((cnt.2 _ G1.conds.1).mp rfl) s1 h1 it b1 b2 b3
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := G1.regs
    have hlt : i + 1 < cs.length := by have := (cnt.2 _ G1.conds.1).not.mp (by decide); omega
    refine next.2 hlt s1 ⟨h1, it, b1, b2, b3, b4, b5.trans cnt.1, b6, b7.trans ?_⟩
    show cb + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 56 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

omit hk hcb hnk hz hpm hzp H hpl h0 hN in
/-- The slot of an input lane, as the code computes it. -/
theorem lane_slot {E : Env} {c : Nat} (hc : c < 210) (h : (Sym.var 33).eval E = BitVec.ofNat 64 c) {t : Bool} (ht : laneC.eval E = t) (h86 : 86 < c) :
    (t = true ↔ 91 ≤ c ∧ c < 116) ∧ (91 ≤ c → (ad (.var 33) (.lit 18446744073709551525)).eval E = BitVec.ofNat 64 (c - 91)) := by
  have e : (ad (.var 33) (.lit 18446744073709551525)).eval E = BitVec.ofNat 64 (c + 18446744073709551525) := ad_nat h rfl
  have e2 : (BitVec.ofNat 64 (c + 18446744073709551525)).toNat = (c + 18446744073709551525) % 2 ^ 64 := BitVec.toNat_ofNat _ _
  refine ⟨?_, fun h91 ↦ e.trans (BitVec.eq_of_toNat_eq ?_)⟩
  · rw [ult_iff ht, e, e2, show ((Sym.lit 25).eval E).toNat = 25 from rfl]
    omega
  · rw [e2, BitVec.toNat_ofNat]
    omega

/-- **One claim.** -/
theorem slot_step (h : SlotAt' 6367 i st) (hi : i < cs.length) (hq : PlaceAt d0 pl 5 qi) (ok : SlotOk d0 pl qi F cs[i]) (next : Next) : Eventually (step1 Host.exe) R st := by
  have K := h.here.kept
  obtain ⟨hn, hF, hc, hs⟩ := ok
  have it := h.items i hi
  rw [ite_eq_right (Nat.lt_irrefl _)] at it
  obtain ⟨⟨-, c2, -⟩, q, ⟨⟨cw, v1, v2, v3, -⟩, -⟩, -⟩ := it
  have se := (own_seen H K hcb).part (o := 56 * i) (k := 56) (by simp only; omega) (by decide)
  have tcw : (BitVec.ofNat 64 cw).toNat = cw := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v1.1]
  have tn : (BitVec.ofNat 64 cs[i].point.length).toNat = cs[i].point.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tc : (BitVec.ofNat 64 cs[i].column).toNat = cs[i].column := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have w0 : ProverAsm.Runtime.WordAt st.data.dmem (cb + BitVec.ofNat 64 (56 * i)) 8 (BitVec.ofNat 64 cw).toNat := by rw [tcw]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt v1
  have w1 : ProverAsm.Runtime.WordAt st.data.dmem (cb + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 8) 8 q.toNat := ProverAsm.Bus.X64.wordAt_of_usizeAt v2
  have w2 : ProverAsm.Runtime.WordAt st.data.dmem (cb + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 16) 8 (BitVec.ofNat 64 cs[i].point.length).toNat := by rw [tn]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt v3
  have w3 : ProverAsm.Runtime.WordAt st.data.dmem (cb + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 24) 8 (BitVec.ofNat 64 cs[i].column).toNat := by rw [tc]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt c2
  refine go H hpl K okSlot [cb + BitVec.ofNat 64 (56 * i), 0, cap, cb, e, BitVec.ofNat 64 (56 * (cs.length - i)), pl, 0, 0, 0, 0, 0, BitVec.ofNat 64 cw, q, BitVec.ofNat 64 cs[i].point.length, BitVec.ofNat 64 cs[i].column] 0 rfl rfl h.here.pc
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact se) (List.pairwise_singleton _ _) (.inl rfl) h.here.reach ⟨h.regs.rax, h.regs.r12, h.regs.rdx, h.regs.r15, h.regs.rcx, h.regs.r14, reg_base h.regs.rbx rfl, trivial⟩
    ⟨by rw [← BitVec.add_zero (cb + BitVec.ofNat 64 (56 * i))] at w0; exact w0, w1, w2, w3, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, trivial⟩
  all_goals
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, -⟩ := G1.regs
    replace b10 : reg s1.data .rbx = cb + BitVec.ofNat 64 (56 * i) := b10.trans (ptr0_eval _ _)
    obtain ⟨h1, o1⟩ := h.leaf H hk hcb hnk hz G1 K1 ⟨b1, b2, b3, b4, b5, b9, b10⟩
    have hd := HeadRegs.same H hk hcb hnk hz (st := st) (st' := s1) (i := i) ⟨b6, b7, b8, w0, w1, w2⟩ hi o1
  · have g1 := (ule_nat (x := cs[i].column) (y := 86) G1.conds.1 rfl rfl (by omega) (by decide)).mp rfl
    have g2 := (ult_nat (x := cs[i].column) (y := 73) (not_eval G1.conds.2.1) rfl rfl (by omega) (by decide)).not.mp (by decide)
    have es : keccakSlot cs[i].column = some (cs[i].column - 23) := by rw [ProverAsm.Model.Witness.Columns.keccakSlot_eq, ite_eq_left (by omega)]
    refine go H hpl K1 okSlotB [cb + BitVec.ofNat 64 (56 * i), 0, cap, cb, e, BitVec.ofNat 64 (56 * (cs.length - i)), pl, 0, 0, 0, 0, 0, BitVec.ofNat 64 cw, q, BitVec.ofNat 64 cs[i].point.length, BitVec.ofNat 64 cs[i].column] 0 rfl rfl h1.here.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl)
      h1.here.reach ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun s2 G2 K2 ↦ ?_, trivial⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, -⟩ := G2.regs
    obtain ⟨h2, o2⟩ := h1.leaf H hk hcb hnk hz G2 K2 ⟨d1, d2, d3, d4, d5, d9, d10⟩
    obtain ⟨s, hs1, hs2⟩ := hs.resolve_right fun hx ↦ by rw [es] at hx; exact absurd hx.1 (by simp)
    obtain rfl := Option.some.inj (es.symm.trans hs1)
    refine slot_keccak H hk hcb hnk hz hpl hpm hzp h0 hN h2 hi (HeadRegs.same H hk hcb hnk hz (st := s1) (st' := s2) (i := i) ⟨d6, d7, d8, hd.w0, hd.w1, hd.w2⟩ hi o2) (d11.trans ?_) hn hq hs2 hF next
    rw [ad_nat (x := 18446744073709551593) (y := cs[i].column) rfl rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · have g2 := (ule_nat (x := cs[i].column) (y := 86) G1.conds.2.1 rfl rfl (by omega) (by decide)).not.mp (by decide)
    obtain ⟨g1, g3⟩ := lane_slot hc rfl G1.conds.1 (by omega)
    replace g1 := g1.mp rfl
    have es : keccakSlot cs[i].column = some (cs[i].column - 91) := by rw [ProverAsm.Model.Witness.Columns.keccakSlot_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
    obtain ⟨s, hs1, hs2⟩ := hs.resolve_right fun hx ↦ by rw [es] at hx; exact absurd hx.1 (by simp)
    obtain rfl := Option.some.inj (es.symm.trans hs1)
    exact slot_keccak H hk hcb hnk hz hpl hpm hzp h0 hN h1 hi hd (b11.trans (g3 g1.1)) hn hq hs2 hF next
  · have g2 := (ule_nat (x := cs[i].column) (y := 86) G1.conds.2.1 rfl rfl (by omega) (by decide)).not.mp (by decide)
    have g1 := (lane_slot hc rfl G1.conds.1 (by omega)).1.not.mp (by decide)
    have es : keccakSlot cs[i].column = none := by rw [ProverAsm.Model.Witness.Columns.keccakSlot_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact slot_own H hk hcb hnk hz hpl hpm hzp h0 hN h1 hi hd b11 hc (hs.resolve_left fun ⟨s, hx, _⟩ ↦ by rw [es] at hx; cases hx).2 hF next
  · have g2 := (ult_nat (x := cs[i].column) (y := 73) (not_eval G1.conds.1) rfl rfl (by omega) (by decide)).mp rfl
    have es : keccakSlot cs[i].column = none := by rw [ProverAsm.Model.Witness.Columns.keccakSlot_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact slot_own H hk hcb hnk hz hpl hpm hzp h0 hN h1 hi hd b11 hc (hs.resolve_left fun ⟨s, hx, _⟩ ↦ by rw [es] at hx; cases hx).2 hF next

/-- **All claims.** -/
theorem slot_loop (hq : PlaceAt d0 pl 5 qi) (ok : ∀ c ∈ cs, SlotOk d0 pl qi F c)
    (cont : ∀ s, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 pubL d0 6286 own kp σ' s → SlotItems kp s.data.dmem cb cs F cs.length → reg s.data .rax = cap → reg s.data .r12 = cb → reg s.data .rdx = e → Eventually (step1 Host.exe) R s) :
    ∀ n i, i + n + 1 = cs.length → ∀ st, SlotAt' 6367 i st → Eventually (step1 Host.exe) R st
  | 0, i, hi, st, h => slot_step H hk hcb hnk hz hpl hpm hzp h0 hN h (by omega) hq (ok _ (List.getElem_mem _)) ⟨fun e s h1 h2 ↦ cont s h1 (e ▸ h2), fun hx ↦ absurd hx (by omega)⟩
  | n + 1, i, hi, st, h => slot_step H hk hcb hnk hz hpl hpm hzp h0 hN h (by omega) hq (ok _ (List.getElem_mem _)) ⟨fun hx ↦ absurd hx (by omega), fun _ s h1 ↦ slot_loop hq ok cont n (i + 1) (by omega) s h1⟩

end

#guard_axioms slot_loop

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
