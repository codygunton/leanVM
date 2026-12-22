module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Read
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Read

/-!
# What the staging's chains establish, and `run_group`'s template read off (x86-64)

- `subWords`: the words a chain's last template must hold, checked by one merge of two ordered
  lists (`subWords_sound`).
- `lowByte`: a register's low byte, from a literal or a byte merged into a value.
- `bchain`: the value of eight bytes stored one at a time, as the executor builds it, and its bytes
  (`bchain_byte`).
- `same_word`: a word two templates both hold, across what a chain keeps, is kept.
- `atCut_T90`: the machine is at `run_group`'s template `T90 half`, its variables read off (`Vlay`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Runtime (WordAt wordOf addrOf)

@[expose] public section

/-- The words `es` are all in `ws`, both in order (`wordLe`). -/
def subWords : List Write → List Write → Bool
  | [], _ => true
  | _ :: _, [] => false
  | e :: es, w :: ws => if e == w then subWords es ws else subWords (e :: es) ws
termination_by es ws => es.length + ws.length

/-- A register's low byte, when it is known. -/
def lowByte : Sym → Option Nat
  | .lit n => some (n % 256)
  | .bin .merge .W8 _ (.lit n) => some (n % 256)
  | _ => none

/-- Bytes stored one at a time into a word, the first the lowest. -/
def bchain : List Sym → Sym
  | [] => .lit 0
  | [x] => x
  | x :: xs => .bin .add .W64 x (.bin .shl .W64 (bchain xs) (.lit 8))

/-- The variables of `run_group`'s prologue read off memory `d`: the frame's and the box's words,
the tables' entries, RAX `rax`. -/
def Vlay [Kraken.Labels] (d : DataMem) (G : Geo) (rax : BitVec 64) (i : Nat) : BitVec 64 :=
  if i < 788 then rd d (G.F + BitVec.ofNat 64 (8 * i))
  else if i < 4540 then rd d (G.box + BitVec.ofNat 64 (8 * (i - 788)))
  else if i < 4548 then BitVec.ofNat 64 (wordOf d (jtAddr ((i - 4540) / 4) + BitVec.ofNat 64 (4 * ((i - 4540) % 4))) 4)
  else if i = 4548 then rax
  else 0

end

public section

theorem subWords_sound : ∀ (es ws : List Write), subWords es ws = true → ∀ e ∈ es, e ∈ ws
  | [], _, _, _, he => absurd he List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [subWords] at h
  | e :: es, w :: ws, h, x, hx => by
    unfold subWords at h
    split at h
    · rename_i hew
      have hew : e = w := by simpa using hew
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hew ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (subWords_sound es ws h x hx)
    · exact List.mem_cons_of_mem _ (subWords_sound (e :: es) ws h x hx)
termination_by es ws => es.length + ws.length

section
variable [Kraken.Labels] {env : Env}

theorem lowByte_sound {s : Sym} {b : Nat} (h : lowByte s = some b) : (s.eval env).toNat % 256 = b := by
  unfold lowByte at h
  split at h
  · cases h
    simp only [Sym.eval, BitVec.toNat_ofNat]
    omega
  · cases h
    rename_i x n
    have h8 : (BitVec.setWidth 8 ((Sym.bin .merge .W8 x (.lit n)).eval env)) = BitVec.ofNat 8 n := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [Sym.eval, BinOp.apply, low, BitVec.replaceLow, BitVec.getLsbD_setWidth, Width.bits]
      rw [show BitVec.append = fun (a : BitVec (64 - 8)) (b : BitVec 8) ↦ a ++ b from rfl]
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
      simp [hi, show i < 64 by omega]
    have := congrArg BitVec.toNat h8
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [show (256 : Nat) = 2 ^ 8 from rfl, this]
  · cases h


omit [Kraken.Labels] in
/-- Two numbers equal modulo `256` are the same byte. -/
theorem uint8_ofNat_eq {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  apply UInt8.toNat.inj
  simp
  omega

omit [Kraken.Labels] in
/-- Bits `k` to `k + n` of `a`, read below `2^m` for `k + n ≤ m`. -/
theorem mod_div_mod {a m k n : Nat} (h : k + n ≤ m) : a % 2 ^ m / 2 ^ k % 2 ^ n = a / 2 ^ k % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < n
  · simp [hi, show i + k < m by omega]
  · simp [hi]

omit [Kraken.Labels] in
/-- **A byte stored below a word shifted by a byte**: byte `0` is the byte, byte `j + 1` the word's
byte `j`. -/
theorem byte_addShl (x y : BitVec 64) (hx : x.toNat < 256) :
    byteOf (x + (y <<< 8)) 0 = byteOf x 0 ∧ ∀ j < 7, byteOf (x + (y <<< 8)) (j + 1) = byteOf y j := by
  have hY : (y <<< 8).toNat = 256 * (y.toNat % 2 ^ 56) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 256 * 2 ^ 56 by norm_num,
      Nat.mul_comm (y.toNat), show (2 : Nat) ^ 8 = 256 by norm_num, Nat.mul_mod_mul_left]
  have hS : (x + (y <<< 8)).toNat = x.toNat + 256 * (y.toNat % 2 ^ 56) := by
    rw [BitVec.toNat_add, hY]
    have : y.toNat % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by norm_num)
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨uint8_ofNat_eq ?_, fun j hj ↦ uint8_ofNat_eq ?_⟩
  · rw [hS]; simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]; omega
  · rw [hS, show 8 * (j + 1) = 8 + 8 * j by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      show (2 : Nat) ^ 8 = 256 by norm_num, Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_of_lt hx, Nat.zero_add, show (256 : Nat) = 2 ^ 8 by norm_num,
      mod_div_mod (by omega)]

/-- **The bytes of `bchain`**: byte `i` is element `i`'s, the elements bytes. -/
theorem bchain_byte : ∀ (l : List Sym), (∀ x ∈ l, (x.eval env).toNat < 256) → l.length ≤ 8 →
    ∀ i (hi : i < l.length), byteOf ((bchain l).eval env) i = byteOf (l[i].eval env) 0
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | [x], _, _, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    rfl
  | x :: y :: ys, hb, hl, i, hi => by
    have hx := hb x List.mem_cons_self
    have hstep := byte_addShl (x.eval env) ((bchain (y :: ys)).eval env) hx
    have heval : (bchain (x :: y :: ys)).eval env = x.eval env + ((bchain (y :: ys)).eval env <<< 8) := by
      simp only [bchain, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rfl
    rw [heval]
    rcases i with _ | j
    · exact hstep.1
    · simp only [List.length_cons] at hi hl
      rw [hstep.2 j (by omega), bchain_byte (y :: ys) (fun z hz ↦ hb z (List.mem_cons_of_mem _ hz))
        (by simp; omega) j (by simpa using hi)]
      rfl


/-- **A word both templates hold is kept** across what a chain keeps. -/
theorem same_word {L : Layout} {T T' : CutT} {V : Nat → BitVec 64} {m m' : MachineData}
    (hA : AtCut L T V m) (hA' : AtCut L T' V m') (hat : L.at m' V = L.at m V) {w : Write}
    (hw : w ∈ T.words) (hw' : w ∈ T'.words) (hc : closedB w.v = true) {i : Nat} (hi : i < w.n) :
    m'.dmem.get? ((L.env m V).base w.r + BitVec.ofNat 64 (w.off + i)) =
      m.dmem.get? ((L.env m V).base w.r + BitVec.ofNat 64 (w.off + i)) := by
  have hb : (L.env m' V).base w.r = (L.env m V).base w.r := by
    simp only [Env.base, Layout.env_regions, hat]
  rw [← hb, hA'.word hw' hi, eval_closed_at hat hc, hb, hA.word hw hi]

/-- `run_group`'s regions placed by `G`. -/
def layAt (G : Geo) : List (BitVec 64 × Nat) := [(G.F, 6304), (G.box, 30016), (jtAddr 0, 16), (jtAddr 1, 16)]

theorem Vlay_frame {d : DataMem} {G : Geo} {rax : BitVec 64} {i : Nat} (h : i < 788) :
    Vlay d G rax i = rd d (G.F + BitVec.ofNat 64 (8 * i)) := by
  unfold Vlay; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem Vlay_box {d : DataMem} {G : Geo} {rax : BitVec 64} {j : Nat} (h : j < 3752) :
    Vlay d G rax (788 + j) = rd d (G.box + BitVec.ofNat 64 (8 * j)) := by
  unfold Vlay
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    Nat.add_sub_cancel_left]

theorem Vlay_jt {d : DataMem} {G : Geo} {rax : BitVec 64} {t j : Nat} (ht : t < 2) (hj : j < 4) :
    Vlay d G rax (jtVar t j) = BitVec.ofNat 64 (wordOf d (jtAddr t + BitVec.ofNat 64 (4 * j)) 4) := by
  unfold Vlay jtVar
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show (4540 + 4 * t + j - 4540) / 4 = t by omega,
    show (4540 + 4 * t + j - 4540) % 4 = j by omega]

theorem Vlay_rax {d : DataMem} {G : Geo} {rax : BitVec 64} : Vlay d G rax raxVar = rax := by
  unfold Vlay raxVar; simp

omit [Kraken.Labels] in
/-- A word's bytes as a 64-bit value's, for words of at most eight bytes. -/
theorem byte_wordAt8 {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) (hn : n ≤ 8)
    {i : Nat} (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 v) i) := by
  rw [h.byte hi, byteOf, BitVec.toNat_ofNat]
  congr 1
  refine uint8_ofNat_eq ?_
  rw [show (256 : Nat) = 2 ^ 8 by norm_num, mod_div_mod (by omega), ← Nat.pow_mul,
    show 8 * i = 8 * i from rfl]

/-- **The machine at `run_group`'s prologue template**, its variables read off: the regions where
`G` says, RSP and R15 the frame and the box, R14 the first table, R10 the group, the word at
`RSP + 8` the second pass's slot base. -/
theorem atCut_T90 {G : Geo} {m : MachineData} {half : Nat} (hG : GeoOk G m.dmem)
    (hrsp : reg m .rsp = G.F) (hr15 : reg m .r15 = G.box) (hr14 : reg m .r14 = jtAddr 0)
    (hr10 : reg m .r10 = BitVec.ofNat 64 half)
    (h8 : WordAt m.dmem (G.F + 8#64) 8 ((2 ^ 64 - 16 + 64 * half) % 2 ^ 64)) :
    AtCut lay (T90 half) (Vlay m.dmem G (reg m .rax)) m := by
  set V := Vlay m.dmem G (reg m .rax) with hV
  set env := lay.env m V with henv
  have hat : lay.at m V = layAt G := by
    simp only [NativeRustcX64.reg] at hrsp hr15
    simp only [Layout.at, lay, layAt, List.map_cons, List.map_nil, Base.addr, hrsp, hr15]
    rfl
  have hregions : env.regions = layAt G := hat
  have hb0 : env.base 0 = G.F := by simp [Env.base, hregions, layAt]
  have hb1 : env.base 1 = G.box := by simp [Env.base, hregions, layAt]
  have hbt : ∀ t < 2, env.base (2 + t) = jtAddr t := fun t ht ↦ by
    interval_cases t <;> simp [Env.base, hregions, layAt]
  have hfr := hG.regs (G.F, 6304) (by simp [slayAt])
  have hbx := hG.regs (G.box, 30112) (by simp [slayAt])
  have hfb : Apart G.F 6304 G.box 30112 := hG.apart 0 (by decide) 1 (by decide) _ _ rfl rfl
  have hj0 := hG.jt 0 (by decide)
  have hj1 := hG.jt 1 (by decide)
  have hboxM : Mapped m.dmem G.box 30016 := fun i hi ↦ hbx.1 i (by omega)
  have hboxN : NoWrap G.box 30016 := by have := hbx.2; simp only [NoWrap] at this ⊢; omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ?_ fun r r' b b' n n' hr hne h1 h2 ↦ ?_
    · rw [hregions]
      exact ⟨hfr, ⟨hboxM, hboxN⟩, ⟨hj0.1, hj0.2.1⟩, ⟨hj1.1, hj1.2.1⟩, trivial⟩
    · rw [hregions] at h1 h2
      have hr2 : r < 2 := by
        have := (List.getElem?_eq_some_iff.mp h1).1
        simp only [layAt, List.length_cons, List.length_nil] at this
        by_contra hc
        apply hr
        show r ∈ [2, 3]
        simp; omega
      have hr4 : r' < 4 := by
        have := (List.getElem?_eq_some_iff.mp h2).1; simpa [layAt] using this
      unfold Apart at hfb hj0 hj1 ⊢
      interval_cases r <;> interval_cases r' <;> simp [layAt] at h1 h2 hne <;>
        obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;> omega
  refine AtCut.of hwf (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by simp [T90] at hp)
    (fun q hq ↦ ?_)
  · simp only [T90, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show reg m .rsp = (Sym.ptr 0 0).eval env
      simp [Sym.eval, hb0, hrsp]
    · show reg m .r15 = (Sym.ptr 1 0).eval env
      simp [Sym.eval, hb1, hr15]
    · show reg m .r14 = (Sym.label jt0).eval env
      rw [hr14]; rfl
    · show reg m .r10 = (Sym.lit half).eval env
      rw [hr10]; rfl
    · show reg m .rax = (Sym.var raxVar).eval env
      exact (Vlay_rax (d := m.dmem) (G := G)).symm
  · simp only [T90, List.mem_append, List.mem_map, List.mem_range] at hw
    rcases hw with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · by_cases h1 : j = 1
      · subst h1
        simp only [ite_true] at hi ⊢
        rw [hb0, ← addr_add]
        exact byte_wordAt8 h8 (by decide) hi
      · simp only [h1, ite_false] at hi ⊢
        rw [hb0, ← addr_add, byte_rd (Mapped.sub hfr.1 (by omega)) hi,
          show (Sym.var j).eval env = V j from rfl, hV, Vlay_frame hj]
    · simp only at hi ⊢
      rw [hb1, ← addr_add, byte_rd (Mapped.sub hboxM (by omega)) hi,
        show (Sym.var (788 + j)).eval env = V (788 + j) from rfl, hV, Vlay_box hj]
    · simp only at hi ⊢
      rw [show (2 : Nat) = 2 + 0 from rfl, hbt 0 (by decide), ← addr_add,
        show (Sym.var (jtVar 0 j)).eval env = V (jtVar 0 j) from rfl, hV, Vlay_jt (by decide) hj]
      exact byte_wordAt8 ⟨Mapped.sub hj0.1 (by omega), rfl⟩ (by decide) hi
    · simp only at hi ⊢
      rw [show (3 : Nat) = 2 + 1 from rfl, hbt 1 (by decide), ← addr_add,
        show (Sym.var (jtVar 1 j)).eval env = V (jtVar 1 j) from rfl, hV, Vlay_jt (by decide) hj]
      exact byte_wordAt8 ⟨Mapped.sub hj1.1 (by omega), rfl⟩ (by decide) hi
  · simp only [lay, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact alignFact_ok (env := env) (b := G.F) (n := 6304) (by rw [hregions]; rfl) hG.frAl
    · exact alignFact_ok (env := env) (b := G.box) (n := 30016) (by rw [hregions]; rfl) hG.boxAl

end

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
