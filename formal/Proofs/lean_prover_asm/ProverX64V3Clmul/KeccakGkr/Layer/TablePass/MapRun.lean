module

public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.MapVals
public import ProverX64V3Clmul.KeccakGkr.Value.Ctx
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc
public import ProverAsm.Model.KeccakGkr.Callees.Equiv
import ProverAsm.Heavy

/-!
# `RowMaps::rows` on the machine (x86-64)

From its loop's head (191) to its end (469), the inlined `RowMaps::rows` writes the two rows of a block (`rows_go`): `BlkJob` is the block's job, `BlkJob.In` what the code
reads, `BlkJob.At` what is done after `N` of the `300` output words of a register (run `p` of 32 positions, group `h`, word `k`: number `6 p + 3 h + k`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ptr0 lim_at keepsR keepsR_reg written_bits bitVal)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)
open ProverX64V3Clmul.KeccakGkr.RowsSums (nv_lit nv_add nv_mul nv_mul' nv_shl nv_eq nv_not)

@[expose] public section

/-! ## Parts of windows -/

/-- The part `c` of the regions `rs`: `c.2.2` bytes from byte `c.2.1` of region `c.1`. -/
def cutR (rs : List (BitVec 64 × Nat)) (c : Nat × Nat × Nat) : BitVec 64 × Nat := ((rs.getD c.1 (0, 0)).1 + BitVec.ofNat 64 c.2.1, c.2.2)

/-- The parts `cs` are in the regions `rs`, `ro` of which are only read, and each part but those of `ro'` is apart from the others. -/
def CutOk (rs : List (BitVec 64 × Nat)) (ro : List Nat) (cs : List (Nat × Nat × Nat)) (ro' : List Nat) : Prop :=
  (∀ c ∈ cs, c.1 < rs.length ∧ 0 < c.2.2 ∧ c.2.1 + c.2.2 ≤ (rs.getD c.1 (0, 0)).2) ∧
    ∀ i c, cs[i]? = some c → i ∉ ro' → c.1 ∉ ro ∧ ∀ j c', j ≠ i → cs[j]? = some c' → c.1 ≠ c'.1 ∨ c.2.1 + c.2.2 ≤ c'.2.1 ∨ c'.2.1 + c'.2.2 ≤ c.2.1

/-! ## A block's job -/

/-- **A block's rows**: the frame at `B`, the block `blk` at `src`, the matrices `mats`' tables at `tb`, the two rows to `D`. -/
structure BlkJob where
  B : BitVec 64
  src : BitVec 64
  tb : BitVec 64
  D : BitVec 64
  mats : ℕ → ℕ → ℕ
  blk : ℕ → ℕ

namespace BlkJob
variable (J : BlkJob)

/-- The job's regions. -/
def regs [Kraken.Labels] : List (BitVec 64 × Nat) := [(J.B, 1416), (J.src, 102400), (J.tb, 24576), (J.D, 76800), (addrOf nibbleMask, 1)]

/-- The frame's bytes that the code uses. -/
def Tmp (q : BitVec 64) : Prop := ∃ i, (72 ≤ i ∧ i < 104 ∨ 168 ≤ i ∧ i < 1384) ∧ q = J.B + BitVec.ofNat 64 i

def Wrote (q : BitVec 64) : Prop := J.Tmp q ∨ ∃ i < 76800, q = J.D + BitVec.ofNat 64 i

/-- What the code reads besides its frame. -/
structure In [Kraken.Labels] (d : DataMem) : Prop where
  src : ∀ w < 12800, WordAt d (J.src + BitVec.ofNat 64 (8 * w)) 8 (J.blk w)
  tab : ∀ t < 32, ∀ o < 24, ∀ i < 32, WordAt d (J.tb + BitVec.ofNat 64 (768 * t + 32 * o + i)) 1 (nibbleTable (J.mats t o) i)
  mask : d.get? (addrOf nibbleMask) = some 15

/-- Output byte `r` of word `k` of position `j` in row `h`. -/
def byte (h k j r : Nat) : Nat := outByteM J.mats J.blk j h (8 * k + r)

/-- **After `N` registers of output words**, from `s0`. -/
structure At (s0 : MachineData) (N : Nat) (m : MachineData) : Prop where
  regs : ∀ r, clob.contains r = false → reg m r = reg s0 r
  df : m.df = s0.df
  kept : Kept s0.dmem m.dmem
  same : SameOutside s0.dmem m.dmem J.Wrote
  out : ∀ h < 2, ∀ k < 3, ∀ j < 1600, ∀ r < 8, 6 * (j / 32) + 3 * h + k < N →
    m.dmem.get? (J.D + BitVec.ofNat 64 (38400 * h + 12800 * k + 8 * j + r)) = some (UInt8.ofNat (J.byte h k j r))

/-- The first `T` input bytes of group `h` of the positions from `32 p`, transposed in the frame. -/
def Split (p h T : Nat) (d : DataMem) : Prop :=
  ∀ t < T, ∀ n < 32, d.get? (J.B + BitVec.ofNat 64 (360 + 32 * t + n)) = some (UInt8.ofNat (groupByte J.blk (32 * p + n) h t))

/-- The sum of an output byte after the first `T` input bytes. -/
def part (h o j T : Nat) : Nat := (List.range T).foldl (fun acc t ↦ acc ^^^ nibbleProduct (nibbleTable (J.mats t o)) (groupByte J.blk j h t)) 0

/-- The sums' registers after the first `T` input bytes. -/
def Sums (p h k T : Nat) (m : MachineData) : Prop := ∀ r < 8, ∀ n < 32, vb m (accReg r) n = J.part h (8 * k + r) (32 * p + n) T

/-- The nibbles' mask is in its register. -/
def _root_.ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Mask (m : MachineData) : Prop := ∀ j < 8, lane64 (m.zmms.get512 .mm12) j = BitVec.ofNat 64 (if j < 4 then nibM else 0)

end BlkJob

end

public section

/-! ## Parts of windows -/

section
variable {Rd Wr : BitVec 64 → Prop} {d d' : DataMem} {rs : List (BitVec 64 × Nat)} {ro ro' : List Nat} {cs : List (Nat × Nat × Nat)}

/-- **Windows inside windows.** -/
theorem win_cut (h : Win Rd Wr d rs ro) (hk : Kept d d') (hc : CutOk rs ro cs ro') : Win Rd Wr d' (cs.map (cutR rs)) ro' := by
  have at_ : ∀ c ∈ cs, rs[c.1]? = some (rs.getD c.1 (0, 0)) := fun c h' ↦ by
    have := (hc.1 c h').1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
  refine ⟨fun r hr ↦ ?_, fun i r hi ↦ ?_⟩
  · obtain ⟨c, h1, rfl⟩ := List.mem_map.1 hr
    obtain ⟨m, n, rd⟩ := h.each _ (List.mem_of_getElem? (at_ c h1))
    obtain ⟨-, h2, h3⟩ := hc.1 c h1
    unfold NoWrap at n
    refine ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩
    · show (d'.get? (_ + BitVec.ofNat 64 c.2.1 + BitVec.ofNat 64 j)).isSome
      rw [add_off]; exact hk _ (m _ (by have : j < c.2.2 := hj; omega))
    · show ((rs.getD c.1 (0, 0)).1 + BitVec.ofNat 64 c.2.1).toNat + c.2.2 ≤ 2 ^ 64
      rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
    · show Rd (_ + BitVec.ofNat 64 c.2.1 + BitVec.ofNat 64 j)
      rw [add_off]; exact rd _ (by have : j < c.2.2 := hj; omega)
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨c, hi, rfl⟩ := hi
    by_cases hr : i ∈ ro'
    · exact .inl hr
    obtain ⟨g1, g2⟩ := hc.2 i c hi hr
    have hm := List.mem_of_getElem? hi
    obtain ⟨-, h2, h3⟩ := hc.1 c hm
    obtain ⟨w, ap⟩ := (h.ro _ _ (at_ c hm)).resolve_left g1
    have n := (h.each _ (List.mem_of_getElem? (at_ c hm))).2.1
    unfold NoWrap at n
    refine .inr ⟨fun j hj ↦ ?_, fun j r' hj hr' ↦ ?_⟩
    · show Wr (_ + BitVec.ofNat 64 c.2.1 + BitVec.ofNat 64 j)
      rw [add_off]; exact w _ (by have : j < c.2.2 := hj; omega)
    · rw [List.getElem?_map, Option.map_eq_some_iff] at hr'
      obtain ⟨c', hj', rfl⟩ := hr'
      have hm' := List.mem_of_getElem? hj'
      obtain ⟨-, h2', h3'⟩ := hc.1 c' hm'
      have n' := (h.each _ (List.mem_of_getElem? (at_ c' hm'))).2.1
      unfold NoWrap at n'
      show ((rs.getD c.1 (0, 0)).1 + BitVec.ofNat 64 c.2.1).toNat + c.2.2 ≤ ((rs.getD c'.1 (0, 0)).1 + BitVec.ofNat 64 c'.2.1).toNat ∨
        ((rs.getD c'.1 (0, 0)).1 + BitVec.ofNat 64 c'.2.1).toNat + c'.2.2 ≤ ((rs.getD c.1 (0, 0)).1 + BitVec.ofNat 64 c.2.1).toNat
      rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)]
      by_cases he : c.1 = c'.1
      · have := (g2 j c' hj hj').resolve_left fun h ↦ h he
        rw [he] at n ⊢
        omega
      · have := ap c'.1 _ (Ne.symm he) (at_ c' hm')
        unfold Apart at this
        omega

/-- A loop of `n` iterations. -/
theorem loop {tr : MachineState → (MachineState → Prop) → Prop} {P : Nat → MachineState → Prop} {n : Nat}
    (h : ∀ i < n, ∀ st, P i st → Eventually tr (P (i + 1)) st) {st : MachineState} (h0 : P 0 st) : ∀ m ≤ n, Eventually tr (P m) st
  | 0, _ => .done _ h0
  | m + 1, hm => eventually_trans _ _ _ _ (loop h h0 m (by omega)) fun st' h' ↦ h m (by omega) st' h'

end

/-! ## What stays -/

section
variable [Kraken.Labels] {J : BlkJob} {Rd Wr : BitVec 64 → Prop} {s0 m m' : MachineData} {N : Nat}

/-- What the code only reads is not where it writes. -/
theorem BlkJob.apart (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) {b : BitVec 64} {n : Nat} (hb : (b, n) ∈ [(J.src, 102400), (J.tb, 24576), (addrOf nibbleMask, 1)]) :
    ∀ i < n, ¬ J.Wrote (b + BitVec.ofNat 64 i) := fun i hi hw ↦ by
  obtain ⟨z, hz⟩ : ∃ z, (z = 1 ∨ z = 2 ∨ z = 4) ∧ J.regs[z]? = some (b, n) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h <;> cases h
    · exact ⟨1, .inl rfl, rfl⟩
    · exact ⟨2, .inr (.inl rfl), rfl⟩
    · exact ⟨4, .inr (.inr rfl), rfl⟩
  have a0 := ((W.ro 0 _ rfl).resolve_left (by decide)).2 z _ (by omega) hz.2
  have a3 := ((W.ro 3 _ rfl).resolve_left (by decide)).2 z _ (by omega) hz.2
  have n0 := (W.each (J.B, 1416) (by simp [BlkJob.regs])).2.1
  have n3 := (W.each (J.D, 76800) (by simp [BlkJob.regs])).2.1
  have nz := (W.each _ (List.mem_of_getElem? hz.2)).2.1
  unfold NoWrap at n0 n3 nz
  unfold Apart at a0 a3
  dsimp only at n0 n3 nz a0 a3
  rcases hw with ⟨j, hj, e⟩ | ⟨j, hj, e⟩ <;>
  · have e := congrArg BitVec.toNat e
    rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
    omega

theorem BlkJob.At.read (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) (hA : J.At s0 N m) (h : J.In s0.dmem) : J.In m.dmem where
  src w hw := (h.src w hw).of_agree fun i hi ↦ by rw [add_off]; exact hA.same _ (J.apart W (n := 102400) (by simp) _ (by omega))
  tab t ht o ho i hi := (h.tab t ht o ho i hi).of_agree fun j hj ↦ by rw [add_off]; exact hA.same _ (J.apart W (n := 24576) (by simp) _ (by omega))
  mask := by
    have := hA.same _ (J.apart W (b := addrOf nibbleMask) (n := 1) (by simp) 0 (by decide))
    rw [show addrOf nibbleMask + BitVec.ofNat 64 0 = addrOf nibbleMask from BitVec.add_zero _] at this
    exact this.trans h.mask

/-- The frame's own bytes are not in the rows. -/
theorem BlkJob.tmp_row (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) {q : BitVec 64} (h : J.Tmp q) : ∀ i < 76800, q ≠ J.D + BitVec.ofNat 64 i := fun i hi e ↦ by
  obtain ⟨j, hj, e'⟩ := h
  have a0 := ((W.ro 0 _ rfl).resolve_left (by decide)).2 3 _ (by decide) rfl
  have n0 := (W.each (J.B, 1416) (by simp [BlkJob.regs])).2.1
  have n3 := (W.each (J.D, 76800) (by simp [BlkJob.regs])).2.1
  unfold NoWrap at n0 n3
  unfold Apart at a0
  dsimp only at n0 n3 a0
  have e := congrArg BitVec.toNat (e'.symm.trans e)
  rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
  omega

/-- **A walk that writes only the frame's own bytes.** -/
theorem BlkJob.At.step (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) (hA : J.At s0 N m) (hr : ∀ r, clob.contains r = false → reg m' r = reg m r) (hd : m'.df = m.df)
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem J.Tmp) : J.At s0 N m' where
  regs r h := (hr r h).trans (hA.regs r h)
  df := hd.trans hA.df
  kept q hq := hk q (hA.kept q hq)
  same q hq := (hs q fun h ↦ hq (.inl h)).trans (hA.same q hq)
  out h hh k hk' j hj r hr' hN := (hs _ fun h' ↦ J.tmp_row W h' _ (by omega) rfl).trans (hA.out h hh k hk' j hj r hr' hN)

theorem BlkJob.At.win (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) (hA : J.At s0 N m) {cs : List (Nat × Nat × Nat)} {ro' : List Nat} (hc : CutOk J.regs [1, 2, 4] cs ro') :
    Win Rd Wr m.dmem (cs.map (cutR J.regs)) ro' := win_cut W hA.kept hc

omit [Kraken.Labels] in
/-- The transposed bytes stay when only the frame's first 360 bytes change. -/
theorem BlkJob.Split.keep {p h T : Nat} {d d' : DataMem} (hS : J.Split p h T d) (hT : T ≤ 32) (hd : ∀ i < 1384, 360 ≤ i → d'.get? (J.B + BitVec.ofNat 64 i) = d.get? (J.B + BitVec.ofNat 64 i)) :
    J.Split p h T d' := fun t ht n hn ↦ (hd _ (by omega) (by omega)).trans (hS t ht n hn)

end

/-! ## The steps -/

section
variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {J : BlkJob} {s0 : MachineData}

/-- The registers that hold for the whole of the rows: the frame, the rows, the tables. -/
structure BlkJob.Base (J : BlkJob) (s0 : MachineData) : Prop where
  rsp : reg s0 .rsp = J.B + 8#64
  rbx : reg s0 .rbx = J.D
  r15 : reg s0 .r15 = J.tb + 240#64
  al : J.B.toNat % 32 = 24

/-- Before half `l` of the transpose of group `h` of run `p`. -/
structure BlkJob.SplitAt (J : BlkJob) (k : Nat) (s0 : MachineData) (p h l : Nat) (st : MachineState) : Prop where
  at_ : J.At s0 (6 * p + 3 * h) st.data
  pc : st.pc = Host.addrOf (k + if l = 2 then 341 else 204)
  rax : reg st.data .rax = BitVec.ofNat 64 p
  rcx : reg st.data .rcx = J.D + BitVec.ofNat 64 (256 * p)
  rdx : reg st.data .rdx = BitVec.ofNat 64 h
  rsi : reg st.data .rsi = BitVec.ofNat 64 h
  r13 : reg st.data .r13 = J.src + BitVec.ofNat 64 (2048 * p)
  rdi : reg st.data .rdi = J.src + BitVec.ofNat 64 (2048 * p + 32 * h + 16 * l)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (512 * l)
  split : J.Split p h (16 * l) st.data.dmem

theorem al_fact {env : Env} {r o : Nat} {a : BitVec 64} (hb : env.base r = a) (h : (a + BitVec.ofNat 64 o).toNat % 32 = 0) :
    ((alignFactAt r o 32).1.eval env).toNat < (alignFactAt r o 32).2 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply, hb, low_W64, ext_W64, BitVec.toNat_and, BitVec.ofInt_natCast]
  rw [show (BitVec.ofNat 64 (32 - 1)).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h]
  decide

omit [Host] in
theorem at_eq (a : BitVec 64) {i j : Nat} (h : i = j) : a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j := by rw [h]

theorem ev_ad {env : Env} {a b : Sym} : (ad a b).eval env = a.eval env + b.eval env := by
  simp only [ad, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- A number added to a register. -/
theorem ev_ad_lit {env : Env} {r : Reg64} {v : BitVec 64} (n : Nat) (h : env.regs r = v) : (ad (.lit n) (.reg r)).eval env = v + BitVec.ofNat 64 n := by
  simp only [ad, Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  exact BitVec.add_comm _ _

theorem splitOk {p h l : Nat} (hp : p < 50) (hh : h < 2) (hl : l < 2) :
    CutOk J.regs [1, 2, 4] [(0, 0, 360), (0, 360 + 512 * l, 512), (1, 2048 * p + 32 * h + 16 * l, 2000)] [2] := by
  refine ⟨fun c hc ↦ ?_, fun i c hi hr ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [BlkJob.regs] <;> omega
  · rcases i with _ | _ | _ | i
    · cases hi
      refine ⟨by decide, fun j c' hj hj' ↦ ?_⟩
      rcases j with _ | _ | _ | j <;> cases hj' <;> first | exact absurd rfl hj | (dsimp only; omega)
    · cases hi
      refine ⟨by show 0 ∉ _; decide, fun j c' hj hj' ↦ ?_⟩
      rcases j with _ | _ | _ | j <;> cases hj' <;> first | exact absurd rfl hj | (dsimp only; omega)
    · exact absurd (by decide) hr
    · cases hi

/-- **Half `l` of the transpose.** -/
theorem split_step (hpl : Placed ProverSumsClosure1.code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) (hI : J.In s0.dmem) (hB : J.Base s0) {p h : Nat} (hp : p < 50) (hh : h < 2)
    (l : Nat) (hl2 : l < 2) (st : MachineState) (H : J.SplitAt k s0 p h l st) : Eventually tr (J.SplitAt k s0 p h (l + 1)) st := by
  have W1 := H.at_.win W (splitOk (J := J) hp hh hl2)
  have hI' := H.at_.read W hI
  have nB : J.B.toNat + 1416 ≤ 2 ^ 64 := (W.each (J.B, 1416) (by simp [BlkJob.regs])).2.1
  have hal := hB.al
  have bal : ∀ o, o % 32 = 8 → o < 1416 → (J.B + BitVec.ofNat 64 o).toNat % 32 = 0 := fun o h1 h2 ↦ by
    rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  let E := wenv st.data ([(0, 0, 360), (0, 360 + 512 * l, 512), (1, 2048 * p + 32 * h + 16 * l, 2000)].map (cutR J.regs)) [2] 0
  have b0 : E.base 0 = J.B := BitVec.add_zero _
  have b1 : E.base 1 = J.B + BitVec.ofNat 64 (360 + 512 * l) := rfl
  have b2 : E.base 2 = J.src + BitVec.ofNat 64 (2048 * p + 32 * h + 16 * l) := rfl
  have rsp : reg st.data .rsp = J.B + 8#64 := (H.at_.regs .rsp (by decide)).trans hB.rsp
  have hm : Match E splitS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ trivial trivial ⟨?_, ?_⟩ ⟨?_, ?_, ?_, trivial⟩
    · refine al_fact (o := 0) b1 ?_
      rw [add_off]; exact bal _ (by omega) (by omega)
    · refine allOf_of_forall fun x hx ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi := List.mem_range.1 hi
      exact al_fact b0 (bal _ (by omega) (by omega))
    · show reg st.data .rsp = E.base 0 + _; rw [b0, rsp]; rfl
    · show reg st.data .rdi = E.base 2 + _; rw [b2, ptr0]; exact H.rdi
    · show reg st.data .rsp + reg st.data .r8 = E.base 1 + _
      rw [b1, rsp, H.r8, show BitVec.ofInt 64 (-352) = -(352#64) from rfl]
      rw [show J.B + 8#64 + BitVec.ofNat 64 (512 * l) = J.B + BitVec.ofNat 64 (8 + 512 * l) from add_off _ _ _, BitVec.ofNat_add, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (512 * l) = z
      generalize J.B = b
      bv_omega
  have r8e : (Sym.bin .add .W64 (.lit 512) (.reg .r8)).eval E = BitVec.ofNat 64 (512 * (l + 1)) := by
    rw [nv_add (nv_lit 512) (show (Sym.reg .r8).eval E = _ from H.r8)]; congr 1; omega
  have hex : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 512) (.reg .r8)) (.lit 1024)).eval E = decide (l + 1 = 2) :=
    (nv_eq r8e (nv_lit 1024) (by omega) (by decide)).trans (decide_eq_decide.2 (by omega))
  have post : ∀ {s : MachineState}, Match E wSplit.S0 s.data → s.pc = Host.addrOf (k + if l + 1 = 2 then 341 else 204) → J.SplitAt k s0 p h (l + 1) s := fun {s} h1 pc ↦ by
    have rg : ∀ r, [Reg64.rdi, .r8].contains r = false → reg s.data r = reg st.data r := fun r hr ↦ h1.regs r _ (keepsR_reg keeps.2.2.1 hr)
    have by_ : ∀ q, (∀ i, (72 ≤ i ∧ i < 104 ∨ 168 ≤ i ∧ i < 360 ∨ 360 + 512 * l ≤ i ∧ i < 872 + 512 * l) → q ≠ J.B + BitVec.ofNat 64 i) → s.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      Win.byte W1.wf h1 split_writes fun z hz b n hg i h1 h2 e ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> cases hg <;> dsimp only at h1 h2
        · exact hq i (by omega) (e.trans ((add_off _ _ _).trans (by rw [Nat.zero_add]; rfl)))
        · exact hq i (by omega) (e.trans ((add_off _ _ _).trans (by rw [Nat.zero_add]; rfl)))
        · exact hq (360 + 512 * l + i) (by omega) (e.trans (add_off _ _ _))
    refine ⟨H.at_.step W (fun r hr ↦ rg r ?_) h1.df (h1.kept_ro W1.wf) fun q hq ↦ by_ q fun i hi e ↦ hq ⟨i, by omega, e⟩, pc, (rg _ (by decide)).trans H.rax, (rg _ (by decide)).trans H.rcx,
      (rg _ (by decide)).trans H.rdx, (rg _ (by decide)).trans H.rsi, (rg _ (by decide)).trans H.r13, ?_, (h1.regs .r8 _ split_regs.2).trans r8e, fun t ht n hn ↦ ?_⟩
    · revert hr; cases r <;> decide
    · refine (h1.regs .rdi _ split_regs.1).trans ?_
      refine (ev_ad_lit _ H.rdi).trans ?_
      rw [add_off]; exact at_eq _ (by omega)
    · by_cases hlt : t < 16 * l
      · refine (by_ _ fun i hi e ↦ ?_).trans (H.split t hlt n hn)
        have e := congrArg BitVec.toNat e
        rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
        omega
      · obtain ⟨u, rfl⟩ : ∃ u, t = 16 * l + u := ⟨t - 16 * l, by omega⟩
        obtain ⟨y, hy, hb⟩ := written_bits h1 (r := 1) (n := 512) rfl (by decide) split_sym (o := 32 * u + n) (by omega)
        rw [show J.B + BitVec.ofNat 64 (360 + 32 * (16 * l + u) + n) = J.B + BitVec.ofNat 64 (360 + 512 * l) + BitVec.ofNat 64 (32 * u + n) by rw [add_off]; exact at_eq _ (by omega)]
        refine hy.trans (congrArg some ?_)
        have q1 : (32 * u + n) / 8 % 4 = n / 8 := by omega
        have q2 : (32 * u + n) / 8 / 4 = u := by omega
        have q3 : (32 * u + n) % 8 = n % 8 := by omega
        refine UInt8.toNat_inj.1 (Nat.eq_of_testBit_eq fun b ↦ ?_)
        have hlt : groupByte J.blk (32 * p + n) h (16 * l + u) < 256 := groupByte_lt _ _ _ _
        rw [UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_eq_of_lt hlt]
        by_cases hb8 : b < 8
        · rw [hb b hb8, q1, q2, q3]
          have hw := hI'.src (8 * (32 * p + n) + 4 * h + (16 * l + u) / 8) (by omega)
          have hld : (Sym.load 2 (64 * (8 * (n / 8) + (8 * (n % 8) + b) / 8) + u / 8 * 8) 8).eval E = BitVec.ofNat 64 (J.blk (8 * (32 * p + n) + 4 * h + (16 * l + u) / 8)) :=
            SlotSlices.ld b2 (by rw [add_off, show 2048 * p + 32 * h + 16 * l + (64 * (8 * (n / 8) + (8 * (n % 8) + b) / 8) + u / 8 * 8) = 8 * (8 * (32 * p + n) + 4 * h + (16 * l + u) / 8) by omega]; exact hw)
          show BitVec.getLsbD (Sym.eval E _) _ = _
          rw [hld, SlotSlices.lit_bit (by omega), groupByte, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          rw [show 8 * ((16 * l + u) % 8) + b = 8 * (u % 8) + (8 * (n % 8) + b) % 8 by omega]
          simp [hb8]
        · have z : ∀ x, x < 256 → x.testBit b = false := fun x hx ↦ Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega : 8 ≤ b)))
          rw [z _ y.toNat_lt, z _ hlt]
  have pc0 : st.pc = Host.addrOf (k + 204) := by rw [H.pc, ite_eq_right (by omega)]
  refine Win.walk hl hpl wSplit (ret := 0) W1 pc0 hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ (post h1 ?_), fun s ⟨h1, c1, h3⟩ ↦ .done _ (post h1 ?_), trivial⟩
  · rw [ite_eq_right (of_decide_eq_true ((nv_not hex).symm.trans c1.1))]; exact h3
  · rw [ite_eq_left (Classical.not_not.1 (of_decide_eq_false ((nv_not hex).symm.trans c1.1)))]; exact h3

/-- A walk that writes nothing leaves the memory. -/
theorem BlkJob.At.quiet {N : Nat} {st : MachineState} {m' : MachineData} (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) (hA : J.At s0 N st.data) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} (W1 : Win Rd Wr st.data.dmem rs ro) {S : SState} (h1 : Match (wenv st.data rs ro 0) S m') (hw : writesWithin S [] = true) {L : List Reg64}
    (hL : keepsR S L = true) (hs : ∀ r, clob.contains r = false → L.contains r = false) :
    J.At s0 N m' ∧ (∀ q, m'.dmem.get? q = st.data.dmem.get? q) ∧ ∀ r, L.contains r = false → reg m' r = reg st.data r := by
  have same : ∀ q, m'.dmem.get? q = st.data.dmem.get? q := fun q ↦ Win.byte W1.wf h1 hw fun _ h ↦ absurd h List.not_mem_nil
  have rg : ∀ r, L.contains r = false → reg m' r = reg st.data r := fun r hr ↦ h1.regs r _ (keepsR_reg hL hr)
  exact ⟨hA.step W (fun r hr ↦ rg r (hs r hr)) h1.df (h1.kept_ro W1.wf) fun q _ ↦ same q, same, rg⟩

/-- The registers between the words of a group. -/
structure BlkJob.WordAt' (J : BlkJob) (s0 : MachineData) (p h w : Nat) (m : MachineData) : Prop where
  at_ : J.At s0 (6 * p + 3 * h + w) m
  rax : reg m .rax = BitVec.ofNat 64 p
  rcx : reg m .rcx = J.D + BitVec.ofNat 64 (256 * p)
  rdx : reg m .rdx = BitVec.ofNat 64 h
  r13 : reg m .r13 = J.src + BitVec.ofNat 64 (2048 * p)
  rsi : reg m .rsi = J.D + BitVec.ofNat 64 (256 * p + 38400 * h)
  rdi : reg m .rdi = J.tb + BitVec.ofNat 64 (240 + 256 * w)
  r8 : reg m .r8 = BitVec.ofNat 64 w
  split : J.Split p h 32 m.dmem
  mask : Mask m

/-- Before word `w` of group `h` of run `p`, or after the last. -/
def BlkJob.WordPc (J : BlkJob) (k : Nat) (s0 : MachineData) (p h w : Nat) (st : MachineState) : Prop :=
  J.WordAt' s0 p h w st.data ∧ st.pc = Host.addrOf (k + if w = 3 then 461 else 347)

/-- Before input byte `T` of word `w`, or after the last. -/
structure BlkJob.MapAt (J : BlkJob) (k : Nat) (s0 : MachineData) (p h w T : Nat) (st : MachineState) : Prop where
  at_ : J.WordAt' s0 p h w st.data
  pc : st.pc = Host.addrOf (k + if T = 32 then 416 else 359)
  r9 : reg st.data .r9 = J.tb + BitVec.ofNat 64 (240 + 256 * w + 768 * T)
  r10 : reg st.data .r10 = BitVec.ofNat 64 (32 * T)
  sums : J.Sums p h w T st.data

/-- The sums' registers as they are, in a walk's start. -/
theorem match_acc {env : Env} {S : SState} {m : MachineData} (hz : env.zmms = m.zmms.get512) (h : Match env S m) : Match env (withAcc S) m := by
  have key : ∀ (l : List Nat) (S : SState), Match env S m → Match env (l.foldl (fun S r ↦ S.setVReg (accReg r) (mkLanes 8 (.vreg (accReg r)))) S) m := fun l ↦ by
    induction l with
    | nil => exact fun _ h ↦ h
    | cons r l ih => exact fun S h ↦ ih _ (h.withVReg _ (by rw [← hz]; exact vecOk_vreg _))
  exact key (List.range 8) S h

/-- The mask in a walk's start, and at its end. -/
theorem Mask.vecOk {env : Env} {m : MachineData} (h : Mask m) : VecOk env (mkLanes 4 fun _ ↦ .lit nibM) (m.zmms.get512 .mm12) := fun j hj ↦ by
  rw [h j (by have : 64 * j < 512 := hj; omega), vlaneAt_mkLanes]; split <;> rfl

theorem Mask.of {env : Env} {m : MachineData} (h : VecOk env (mkLanes 4 fun _ ↦ .lit nibM) (m.zmms.get512 .mm12)) : Mask m := fun j hj ↦ by
  rw [h j (by show 64 * j < 512; omega), vlaneAt_mkLanes]; split <;> rfl

theorem mapOk {w T : Nat} (hw : w < 3) (hT : T < 32) : CutOk J.regs [1, 2, 4] [(0, 0, 360), (0, 360 + 32 * T, 32), (2, 768 * T + 256 * w, 256)] [0, 1, 2] := by
  refine ⟨fun c hc ↦ ?_, fun i c hi hr ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [BlkJob.regs] <;> omega
  · rcases i with _ | _ | _ | i <;> first | exact absurd (by decide) hr | cases hi

/-- **An input byte's maps.** -/
theorem map_step (hpl : Placed ProverSumsClosure1.code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) (hI : J.In s0.dmem) (hB : J.Base s0) {p h w : Nat}
    (hw : w < 3) (T : Nat) (hT : T < 32) (st : MachineState) (H : J.MapAt k s0 p h w T st) : Eventually tr (J.MapAt k s0 p h w (T + 1)) st := by
  have W1 := H.at_.at_.win W (mapOk (J := J) hw hT)
  have hI' := H.at_.at_.read W hI
  have nB : J.B.toNat + 1416 ≤ 2 ^ 64 := (W.each (J.B, 1416) (by simp [BlkJob.regs])).2.1
  have hal := hB.al
  let rs := [(0, 0, 360), (0, 360 + 32 * T, 32), (2, 768 * T + 256 * w, 256)].map (cutR J.regs)
  let E := wenv st.data rs [0, 1, 2] 0
  have b0 : E.base 0 = J.B := BitVec.add_zero _
  have b1 : E.base 1 = J.B + BitVec.ofNat 64 (360 + 32 * T) := rfl
  have b2 : E.base 2 = J.tb + BitVec.ofNat 64 (768 * T + 256 * w) := rfl
  have rsp : reg st.data .rsp = J.B + 8#64 := (H.at_.at_.regs .rsp (by decide)).trans hB.rsp
  have hm0 : Match E (initRo [0, 1, 2] [360, 32, 256] [] [] [alignFact 1 32] [(.reg .rsp, 0, 8), (.reg .r9, 2, 240), (ad (.reg .rsp) (.reg .r10), 1, -352)]) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ trivial trivial ⟨?_, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
    · refine al_fact (o := 0) b1 ?_
      rw [add_off, Sym.toNat_add_ofNat _ _ (by omega)]; omega
    · show reg st.data .rsp = E.base 0 + _; rw [b0, rsp]; rfl
    · show reg st.data .r9 = E.base 2 + _
      rw [b2, H.r9, show BitVec.ofInt 64 240 = BitVec.ofNat 64 240 from rfl, add_off]; congr 2; omega
    · show reg st.data .rsp + reg st.data .r10 = E.base 1 + _
      rw [b1, rsp, H.r10, show BitVec.ofInt 64 (-352) = -(352#64) from rfl]
      rw [show J.B + 8#64 + BitVec.ofNat 64 (32 * T) = J.B + BitVec.ofNat 64 (8 + 32 * T) from add_off _ _ _, BitVec.ofNat_add, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (32 * T) = z
      generalize J.B = b
      bv_omega
  have hm : Match E mapsS st.data := (match_acc rfl hm0).withVReg .mm12 H.at_.mask.vecOk
  have r10e : (ad (.lit 32) (.reg .r10)).eval E = BitVec.ofNat 64 (32 * (T + 1)) := by
    rw [ad, nv_add (nv_lit 32) (show (Sym.reg .r10).eval E = _ from H.r10)]; congr 1; omega
  have hex : mapsC.eval E = decide (¬ T + 1 = 32) :=
    nv_not ((nv_eq r10e (nv_lit 1024) (by omega) (by decide)).trans (decide_eq_decide.2 (by omega)))
  refine (execB_go hpl (i := 359) (n := 57) (by decide +kernel) (by decide) maps_exec W1.wf nofun hl (fun r b n hb i hi ↦ (W1.each _ (List.mem_of_getElem? hb)).2.2 i hi)
    (fun r b n hb hr i hi ↦ ((W1.ro r _ hb).resolve_left hr).1 i hi) (by rw [H.pc, ite_eq_right (by omega)]) hm).monoR fun s ⟨h1, h3⟩ ↦ ?_
  obtain ⟨A1, same, rg⟩ := H.at_.at_.quiet W W1 h1 (by unfold writesWithin; rw [maps_writes]; rfl) keeps.2.2.2.2.2.1 (by intro r; cases r <;> decide)
  have msk : Mask s.data := .of (h1.vregs .mm12 _ maps_mask)
  refine ⟨⟨A1, (rg _ (by decide)).trans H.at_.rax, (rg _ (by decide)).trans H.at_.rcx, (rg _ (by decide)).trans H.at_.rdx, (rg _ (by decide)).trans H.at_.r13,
    (rg _ (by decide)).trans H.at_.rsi, (rg _ (by decide)).trans H.at_.rdi, (rg _ (by decide)).trans H.at_.r8, H.at_.split.keep (Nat.le_refl _) fun i _ _ ↦ same _, msk⟩,
    ?_, ?_, (h1.regs .r10 _ maps_regs.2).trans r10e, fun r hr n hn ↦ ?_⟩
  · have h3 : s.pc = if mapsC.eval E then Kraken.Labels.label! mapsLbl else Host.addrOf (k + 416) := h3
    rw [h3, hex]
    by_cases he : T + 1 = 32
    · simp [he]
    · simp only [he, not_false_eq_true, decide_true, ↓reduceIte]; exact hpl.label maps_lbl
  · refine (h1.regs .r9 _ maps_regs.1).trans ?_
    refine (ev_ad_lit _ H.r9).trans ?_
    rw [add_off]; exact at_eq _ (by omega)
  · have hy := H.at_.split T hT n hn
    have e := acc_byte (env := E) (r := r) (n := n) (y := groupByte J.blk (32 * p + n) h T) hn b1 b2 (T := nibbleTable (J.mats T (8 * w + r)))
      (fun i hi ↦ by rw [← (hI'.tab T hT (8 * w + r) (by omega) i hi).2]; exact wordOf_lt_pow _ _ 1) (groupByte_lt _ _ _ _) (by rw [add_off]; exact hy) fun i hi ↦ by
        have := (hI'.tab T hT (8 * w + r) (by omega) i hi).get? (i := 0) (by decide)
        rw [add_off] at this ⊢
        rw [show 768 * T + 256 * w + (32 * r + i) = 768 * T + 32 * (8 * w + r) + i + 0 by omega]
        rw [Nat.pow_zero, Nat.div_one] at this
        exact this
    have v := h1.vregs (accReg r) _ (maps_sym r hr) (n / 8) (by show 64 * (n / 8) < 512; omega)
    unfold vb
    rw [v]
    refine e.trans ?_
    rw [show lb (lane64 (E.zmms (accReg r)) (n / 8)) (n % 8) = vb st.data (accReg r) n from rfl, H.sums r hr n hn, BlkJob.part, BlkJob.part, List.range_succ, List.foldl_append]
    rfl

omit [Host] in
theorem winNil {d : DataMem} : Win Rd Wr d [] [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ _ h ↦ by cases h⟩

/-- **The sums set to zero** (347 to 359). -/
theorem zero_go (hpl : Placed ProverSumsClosure1.code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) {p h w : Nat} (hw : w < 3) {st : MachineState}
    (H : J.WordPc k s0 p h w st) : Eventually tr (J.MapAt k s0 p h w 0) st := by
  obtain ⟨H, hpc⟩ := H
  have hm : Match (wenv st.data [] [] 0) zeroS st.data :=
    (show Match _ (initRo [] []) st.data from match_ofMachine_ro trivial trivial trivial trivial trivial).withVReg .mm12 H.mask.vecOk
  refine Win.walk hl hpl wZero (ret := 0) winNil (by rw [hpc, ite_eq_right (by omega)]) hm ⟨trivial, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨A1, same, rg⟩ := H.at_.quiet W winNil h1 quiets.2.2.2.1 keeps.2.2.2.2.1 (by intro r; cases r <;> decide)
  refine ⟨⟨A1, (rg _ (by decide)).trans H.rax, (rg _ (by decide)).trans H.rcx, (rg _ (by decide)).trans H.rdx, (rg _ (by decide)).trans H.r13,
    (rg _ (by decide)).trans H.rsi, (rg _ (by decide)).trans H.rdi, (rg _ (by decide)).trans H.r8, H.split.keep (Nat.le_refl _) fun i _ _ ↦ same _,
    .of (h1.vregs .mm12 _ zero_mask)⟩, h3, (h1.regs .r9 _ zero_regs.1).trans H.rdi, h1.regs .r10 _ zero_regs.2, fun r hr n hn ↦ ?_⟩
  unfold vb
  rw [h1.vregs _ _ (zero_acc r hr) (n / 8) (by show 64 * (n / 8) < 512; omega)]
  have e : vlaneAt [.lit 0, .lit 0] (n / 8) = .lit 0 := by
    rcases (by omega : n / 8 = 0 ∨ n / 8 = 1 ∨ n / 8 = 2 ∨ n / 8 = 3) with e | e | e | e <;> rw [e] <;> rfl
  rw [e]
  show 0 / 2 ^ (8 * (n % 8)) % 256 = _
  rw [Nat.zero_div]; rfl

/-- The eight sums are the row's words (416 to the next word). -/
theorem words_go (hpl : Placed ProverSumsClosure1.code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) {p h w : Nat} (hp : p < 50) (hh : h < 2) (hw : w < 3)
    {st : MachineState} (H : J.MapAt k s0 p h w 32 st) : Eventually tr (J.WordPc k s0 p h (w + 1)) st := by
  have hc : CutOk J.regs [1, 2, 4] [(3, 38400 * h + 12800 * w + 256 * p, 256)] [] := by
    refine ⟨fun c hc ↦ ?_, fun i c hi hr ↦ ?_⟩
    · obtain rfl := List.mem_singleton.1 hc
      simp [BlkJob.regs]; omega
    · rcases i with _ | i <;> cases hi
      refine ⟨by show 3 ∉ _; decide, fun j c' hj hj' ↦ ?_⟩
      rcases j with _ | j <;> cases hj'
      exact absurd rfl hj
  have W1 := H.at_.at_.win W hc
  let E := wenv st.data ([(3, 38400 * h + 12800 * w + 256 * p, 256)].map (cutR J.regs)) [] 0
  have b0 : E.base 0 = J.D + BitVec.ofNat 64 (38400 * h + 12800 * w + 256 * p) := rfl
  have nD : J.D.toNat + 76800 ≤ 2 ^ 64 := (W.each (J.D, 76800) (by simp [BlkJob.regs])).2.1
  have hm : Match E wordsS st.data := by
    refine (match_acc rfl (show Match E (initRo [] [256] [] [] [] [(ad (.reg .rsi) (.bin .mul .W64 (.reg .r8) (.lit 12800)), 0, 0)]) st.data from
      match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩)).withVReg .mm12 H.at_.mask.vecOk
    show reg st.data .rsi + (Sym.bin .mul .W64 (.reg .r8) (.lit 12800)).eval E = E.base 0 + _
    rw [b0, ptr0, H.at_.rsi, nv_mul (show (Sym.reg .r8).eval E = _ from H.at_.r8) 12800, add_off]
    exact at_eq _ (by omega)
  have r8e : (Sym.bin .add .W64 (.reg .r8) (.lit 1)).eval E = BitVec.ofNat 64 (w + 1) := nv_add (show (Sym.reg .r8).eval E = _ from H.at_.r8) (nv_lit 1)
  have hex : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r8) (.lit 1)) (.lit 3)).eval E = decide (w + 1 = 3) := nv_eq r8e (nv_lit 3) (by omega) (by decide)
  have post : ∀ {s : MachineState}, Match E wWords.S0 s.data → J.WordAt' s0 p h (w + 1) s.data := fun {s} h1 ↦ by
    have rg : ∀ r, [Reg64.rdi, .r8, .r9].contains r = false → reg s.data r = reg st.data r := fun r hr ↦ h1.regs r _ (keepsR_reg keeps.2.2.2.2.2.2.1 hr)
    have by_ : ∀ q, (∀ i < 256, q ≠ J.D + BitVec.ofNat 64 (38400 * h + 12800 * w + 256 * p + i)) → s.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      Win.byte W1.wf h1 words_writes fun z hz b n hg i h1 h2 e ↦ by
        obtain rfl := List.mem_singleton.1 hz
        cases hg
        exact hq i h2 (e.trans (add_off _ _ _))
    refine ⟨⟨fun r hr ↦ (rg r ?_).trans (H.at_.at_.regs r hr), h1.df.trans H.at_.at_.df, fun q hq ↦ h1.kept_ro W1.wf q (H.at_.at_.kept q hq),
      fun q hq ↦ (by_ q fun i hi e ↦ hq (.inr ⟨_, by omega, e⟩)).trans (H.at_.at_.same q hq), fun h' hh' k' hk' j hj r hr hN ↦ ?_⟩,
      (rg _ (by decide)).trans H.at_.rax, (rg _ (by decide)).trans H.at_.rcx, (rg _ (by decide)).trans H.at_.rdx, (rg _ (by decide)).trans H.at_.r13,
      (rg _ (by decide)).trans H.at_.rsi, ?_, (h1.regs .r8 _ words_regs.2).trans r8e, H.at_.split.keep (Nat.le_refl _) fun i h1 h2 ↦ by_ _ fun i' hi' e ↦ ?_,
      .of (h1.vregs .mm12 _ words_mask)⟩
    · revert hr; cases r <;> decide
    · by_cases hlt : 6 * (j / 32) + 3 * h' + k' < 6 * p + 3 * h + w
      · refine (by_ _ fun i hi e ↦ ?_).trans (H.at_.at_.out h' hh' k' hk' j hj r hr hlt)
        have e := congrArg BitVec.toNat e
        rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
        omega
      · obtain ⟨rfl, rfl, hj2⟩ : h' = h ∧ k' = w ∧ j / 32 = p := by omega
        obtain ⟨n, hn, rfl⟩ : ∃ n < 32, j = 32 * p + n := ⟨j % 32, Nat.mod_lt _ (by decide), by omega⟩
        obtain ⟨y, hy, hb⟩ := written_bits h1 (r := 0) (n := 256) rfl (by decide) words_sym (o := 8 * n + r) (by omega)
        rw [show J.D + BitVec.ofNat 64 (38400 * h' + 12800 * k' + 8 * (32 * p + n) + r) = J.D + BitVec.ofNat 64 (38400 * h' + 12800 * k' + 256 * p) + BitVec.ofNat 64 (8 * n + r) by
          rw [add_off]; exact at_eq _ (by omega)]
        refine hy.trans (congrArg some ?_)
        have hS : vb st.data (accReg r) n = J.byte h' k' (32 * p + n) r := H.sums r hr n hn
        have hlt : vb st.data (accReg r) n < 256 := lb_lt _ _
        refine UInt8.toNat_inj.1 (Nat.eq_of_testBit_eq fun b ↦ ?_)
        rw [← hS, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_eq_of_lt hlt]
        by_cases hb8 : b < 8
        · rw [hb b hb8, show (8 * n + r) / 8 = n by omega, show (8 * n + r) % 8 = r by omega, show (8 * r + b) / 8 = r by omega, show (8 * r + b) % 8 = b by omega]
          unfold vb
          rw [lb_bit _ _ hb8]; rfl
        · have z : ∀ x, x < 256 → x.testBit b = false := fun x hx ↦ Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega : 8 ≤ b)))
          rw [z _ y.toNat_lt, z _ hlt]
    · refine (h1.regs .rdi _ words_regs.1).trans ((ev_ad_lit _ H.at_.rdi).trans ?_)
      rw [add_off]; exact at_eq _ (by omega)
    · exact absurd e (J.tmp_row W ⟨i, by omega, rfl⟩ _ (by omega))
  refine Win.walk hl hpl wWords (ret := 0) W1 (by rw [H.pc]; rfl) hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ ⟨post h1, ?_⟩, fun s ⟨h1, c1, h3⟩ ↦ .done _ ⟨post h1, ?_⟩, trivial⟩
  · rw [ite_eq_right (of_decide_eq_true ((nv_not hex).symm.trans c1.1))]; exact h3
  · rw [ite_eq_left (Classical.not_not.1 (of_decide_eq_false ((nv_not hex).symm.trans c1.1)))]; exact h3

/-- Before group `h` of run `p`. -/
structure BlkJob.GroupAt (J : BlkJob) (k : Nat) (s0 : MachineData) (p h : Nat) (st : MachineState) : Prop where
  at_ : J.At s0 (6 * p + 3 * h) st.data
  pc : st.pc = Host.addrOf (k + if h = 2 then 465 else 198)
  rax : reg st.data .rax = BitVec.ofNat 64 p
  rcx : reg st.data .rcx = J.D + BitVec.ofNat 64 (256 * p)
  rdx : h < 2 → reg st.data .rdx = BitVec.ofNat 64 h
  rsi : h < 2 → reg st.data .rsi = BitVec.ofNat 64 h
  r13 : reg st.data .r13 = J.src + BitVec.ofNat 64 (2048 * p)

theorem rg_ev {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {r : Reg64} {v : BitVec 64} (h : reg m r = v) : (Sym.reg r).eval (wenv m rs ro 0) = v := h

/-- The mask's lane, from its byte. -/
theorem rep8_eval {env env' : Env} (h : (Sym.load 0 0 1).eval env = 15#64) : (rep8 (.un .trunc .W8 (.load 0 0 1))).eval env = (Sym.lit nibM).eval env' := by
  have h : env.load 0 0 1 = 15#64 := h
  simp only [rep8, eval_mkBin, Sym.eval, h]
  decide

/-- **A group of a run.** -/
theorem group_step (hpl : Placed ProverSumsClosure1.code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) (hI : J.In s0.dmem) (hB : J.Base s0) {p : Nat} (hp : p < 50)
    (h : Nat) (hh : h < 2) (st : MachineState) (H : J.GroupAt k s0 p h st) : Eventually tr (J.GroupAt k s0 p (h + 1)) st := by
  -- to the transpose
  refine Win.walk hl hpl wGroup (ret := 0) (winNil (d := st.data.dmem)) (by rw [H.pc, ite_eq_right (by omega)]) (match_ofMachine_ro trivial trivial trivial trivial trivial) ⟨trivial, trivial⟩
    ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  obtain ⟨A1, same, rg⟩ := H.at_.quiet W winNil h1 quiets.2.1 keeps.2.1 (by intro r; cases r <;> decide)
  have H0 : J.SplitAt k s0 p h 0 s := ⟨A1, h3, (rg _ (by decide)).trans H.rax, (rg _ (by decide)).trans H.rcx, (rg _ (by decide)).trans (H.rdx hh), (rg _ (by decide)).trans (H.rsi hh),
    (rg _ (by decide)).trans H.r13, by
      refine (h1.regs .rdi _ group_regs.1).trans ?_
      rw [ev_ad, nv_shl (rg_ev (H.rsi hh)) (by decide), rg_ev H.r13, add_off]
      exact at_eq _ (by omega), h1.regs .r8 _ group_regs.2, fun t ht ↦ absurd ht (by omega)⟩
  refine eventually_trans _ _ _ _ (loop (fun l hl2 st h ↦ split_step hpl hl W hI hB hp hh l hl2 st h) H0 2 (Nat.le_refl _)) fun s1 H1 ↦ ?_
  -- to the words
  have hc : CutOk J.regs [1, 2, 4] [(4, 0, 1)] [0] := by
    refine ⟨fun c hc ↦ ?_, fun i c hi hr ↦ ?_⟩
    · obtain rfl := List.mem_singleton.1 hc
      simp [BlkJob.regs]
    · rcases i with _ | i <;> first | exact absurd (by decide) hr | cases hi
  have W2 := H1.at_.win W hc
  refine Win.walk hl hpl wMask (ret := 0) W2 H1.pc (match_ofMachine_ro ⟨rfl, trivial⟩ trivial ⟨BitVec.add_zero _, trivial⟩ trivial trivial) ⟨trivial, trivial⟩
    ⟨fun s2 ⟨g1, _, g3⟩ ↦ ?_, trivial⟩
  obtain ⟨A2, same2, rg2⟩ := H1.at_.quiet W W2 g1 quiets.2.2.1 keeps.2.2.2.1 (by intro r; cases r <;> decide)
  have msk : Mask s2.data := by
    refine .of (env := wenv st.data [] [] 0) fun j hj ↦ ?_
    rw [g1.vregs .mm12 _ mask_lanes j hj, vlaneAt_mkLanes, vlaneAt_mkLanes]
    split
    · have hb : (Sym.load 0 0 1).eval (wenv s1.data ([(4, 0, 1)].map (cutR J.regs)) [0] 0) = 15#64 := by
        have h0 := (H1.at_.read W hI).mask
        show Env.load _ 0 0 1 = _
        simp only [Env.load, List.range_one, List.map_cons, List.map_nil]
        have e : (wenv s1.data [cutR J.regs (4, 0, 1)] [0] 0).base 0 + BitVec.ofNat 64 (0 + 0) = addrOf nibbleMask :=
          (BitVec.add_zero _).trans (BitVec.add_zero _)
        rw [e, show (wenv s1.data [cutR J.regs (4, 0, 1)] [0] 0).mem0 = s1.data.dmem from rfl, h0]
        decide
      exact rep8_eval hb
    · rfl
  have H2 : J.WordPc k s0 p h 0 s2 := ⟨⟨A2, (rg2 _ (by decide)).trans H1.rax, (rg2 _ (by decide)).trans H1.rcx, (rg2 _ (by decide)).trans H1.rdx, (rg2 _ (by decide)).trans H1.r13, by
      refine (g1.regs .rsi _ mask_regs.1).trans ?_
      rw [ev_ad, nv_mul (rg_ev H1.rsi) 38400, rg_ev H1.rcx, add_off]
      exact at_eq _ (by omega), (g1.regs .rdi _ mask_regs.2.1).trans ((H1.at_.regs .r15 (by decide)).trans hB.r15), g1.regs .r8 _ mask_regs.2.2,
      H1.split.keep (Nat.le_refl _) fun i _ _ ↦ same2 _, msk⟩, g3⟩
  refine eventually_trans _ _ _ _ (loop (P := J.WordPc k s0 p h) (n := 3) (fun w hw st h ↦ eventually_trans _ _ _ _ (zero_go hpl hl W hw h) fun _ h ↦
    eventually_trans _ _ _ _ (loop (fun T hT st h ↦ map_step hpl hl W hI hB hw T hT st h) h 32 (Nat.le_refl _)) fun _ h ↦ words_go hpl hl W hp hh hw h) H2 3 (Nat.le_refl _)) fun s3 ⟨H3, hpc3⟩ ↦ ?_
  -- to the next group
  have fin : ∀ {S : SState} {s : MachineState}, Match (wenv s3.data [] [] 0) S s.data → writesWithin S [] = true → keepsR S [.rdx, .rsi] = true → s.pc = Host.addrOf (k + if h + 1 = 2 then 465 else 198) →
      (h + 1 < 2 → S.reg .rdx = some (.lit 1) ∧ S.reg .rsi = some (.lit 1)) → J.GroupAt k s0 p (h + 1) s := fun {S s} h1 q1 q2 pc q3 ↦ by
    obtain ⟨A3, -, rg3⟩ := H3.at_.quiet W winNil h1 q1 q2 (by intro r; cases r <;> decide)
    have e : ∀ h1 : h + 1 < 2, 1 = h + 1 := fun h1 ↦ by omega
    exact ⟨A3, pc, (rg3 _ (by decide)).trans H3.rax, (rg3 _ (by decide)).trans H3.rcx, fun h' ↦ (h1.regs .rdx _ (q3 h').1).trans (by rw [← e h']; rfl),
      fun h' ↦ (h1.regs .rsi _ (q3 h').2).trans (by rw [← e h']; rfl), (rg3 _ (by decide)).trans H3.r13⟩
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · exact Win.walk hl hpl wNext0 (ret := 0) (winNil (d := s3.data.dmem)) hpc3 (match_ofMachine_ro trivial ⟨H3.rdx, trivial⟩ trivial trivial trivial) ⟨trivial, trivial⟩
      ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ (fin h1 quiets.2.2.2.2.1 keeps.2.2.2.2.2.2.2.1 h3 fun _ ↦ next_regs), trivial⟩
  · exact Win.walk hl hpl wNext1 (ret := 0) (winNil (d := s3.data.dmem)) hpc3 (match_ofMachine_ro trivial ⟨H3.rdx, trivial⟩ trivial trivial trivial) ⟨trivial, trivial⟩
      ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ (fin h1 quiets.2.2.2.2.2.1 keeps.2.2.2.2.2.2.2.2.1 h3 fun h ↦ absurd h (by decide)), trivial⟩

/-- Before run `p`, or after the last. -/
structure BlkJob.RunAt (J : BlkJob) (k : Nat) (s0 : MachineData) (p : Nat) (st : MachineState) : Prop where
  at_ : J.At s0 (6 * p) st.data
  pc : st.pc = Host.addrOf (k + if p = 50 then 469 else 191)
  rax : reg st.data .rax = BitVec.ofNat 64 p
  r13 : reg st.data .r13 = J.src + BitVec.ofNat 64 (2048 * p)

/-- **A run of 32 positions.** -/
theorem run_step (hpl : Placed ProverSumsClosure1.code k) (hl : Lift tr Rd Wr) (W : Win Rd Wr s0.dmem J.regs [1, 2, 4]) (hI : J.In s0.dmem) (hB : J.Base s0) (p : Nat) (hp : p < 50)
    (st : MachineState) (H : J.RunAt k s0 p st) : Eventually tr (J.RunAt k s0 (p + 1)) st := by
  refine Win.walk hl hpl wRun (ret := 0) (winNil (d := st.data.dmem)) (by rw [H.pc, ite_eq_right (by omega)]) (match_ofMachine_ro trivial trivial trivial trivial trivial) ⟨trivial, trivial⟩
    ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  obtain ⟨A1, -, rg⟩ := H.at_.quiet W winNil h1 quiets.1 keeps.1 (by intro r; cases r <;> decide)
  have H0 : J.GroupAt k s0 p 0 s := ⟨A1, h3, (rg _ (by decide)).trans H.rax, by
      refine (h1.regs .rcx _ run_regs.1).trans ?_
      rw [ev_ad, nv_shl (rg_ev H.rax) (by decide), rg_ev ((H.at_.regs .rbx (by decide)).trans hB.rbx)]
      exact at_eq _ (by omega), fun _ ↦ h1.regs .rdx _ run_regs.2.1, fun _ ↦ h1.regs .rsi _ run_regs.2.2, (rg _ (by decide)).trans H.r13⟩
  refine eventually_trans _ _ _ _ (loop (fun h hh st H ↦ group_step hpl hl W hI hB hp h hh st H) H0 2 (Nat.le_refl _)) fun s1 H1 ↦ ?_
  have rxe : (Sym.bin .add .W64 (.reg .rax) (.lit 1)).eval (wenv s1.data [] [] 0) = BitVec.ofNat 64 (p + 1) := nv_add (show (Sym.reg .rax).eval _ = _ from H1.rax) (nv_lit 1)
  have hex : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 50)).eval (wenv s1.data [] [] 0) = decide (p + 1 = 50) := nv_eq rxe (nv_lit 50) (by omega) (by decide)
  have post : ∀ {s : MachineState}, Match (wenv s1.data [] [] 0) wEnd.S0 s.data → s.pc = Host.addrOf (k + if p + 1 = 50 then 469 else 191) → J.RunAt k s0 (p + 1) s := fun {s} g1 pc ↦ by
    obtain ⟨A2, -, -⟩ := H1.at_.quiet W winNil g1 quiets.2.2.2.2.2.2 keeps.2.2.2.2.2.2.2.2.2 (by intro r; cases r <;> decide)
    refine ⟨A2, pc, (g1.regs .rax _ end_regs.1).trans rxe, (g1.regs .r13 _ end_regs.2).trans ((ev_ad_lit _ H1.r13).trans ?_)⟩
    rw [add_off]; exact at_eq _ (by omega)
  refine Win.walk hl hpl wEnd (ret := 0) (winNil (d := s1.data.dmem)) H1.pc (match_ofMachine_ro trivial trivial trivial trivial trivial) ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨g1, c1, g3⟩ ↦ .done _ (post g1 ?_), fun s ⟨g1, c1, g3⟩ ↦ .done _ (post g1 ?_), trivial⟩
  · rw [ite_eq_right (of_decide_eq_true ((nv_not hex).symm.trans c1.1))]; exact g3
  · rw [ite_eq_left (Classical.not_not.1 (of_decide_eq_false ((nv_not hex).symm.trans c1.1)))]; exact g3

/-- **A block's two rows**, from the loop's head to its end. -/
theorem rows_go (hpl : Placed ProverSumsClosure1.code k) (hl : Lift tr Rd Wr) {st : MachineState} (W : Win Rd Wr st.data.dmem J.regs [1, 2, 4]) (hI : J.In st.data.dmem)
    (hB : J.Base st.data) (hpc : st.pc = Host.addrOf (k + 191)) (hax : reg st.data .rax = 0) (h13 : reg st.data .r13 = J.src) :
    Eventually tr (fun s ↦ s.pc = Host.addrOf (k + 469) ∧ J.At st.data 300 s.data) st := by
  have H0 : J.RunAt k st.data 0 st := ⟨⟨fun _ _ ↦ rfl, rfl, fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ h ↦ absurd h (by omega)⟩, hpc, hax, h13.trans (BitVec.add_zero _).symm⟩
  exact (loop (fun p hp st H ↦ run_step hpl hl W hI hB p hp st H) H0 50 (Nat.le_refl _)).monoR fun s H ↦ ⟨H.pc, H.at_⟩

omit [Host] in
/-- The digits of bytes put in place one by one. -/
theorem digits_or {B : ℕ → ℕ} (hB : ∀ r, B r < 2 ^ 8) : ∀ n i, i < n → (List.range n).foldl (fun w r ↦ w ||| B r <<< (8 * r)) 0 / 256 ^ i % 256 = B i
  | n + 1, i, hi => by
    have hX := ProverAsm.Model.KeccakGkr.Callees.foldl_or_bytes_lt B hB n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hX, Nat.shiftLeft_eq,
      show (2 : ℕ) ^ (8 * n) = 256 ^ n by rw [Nat.pow_mul]]
    rw [show (2 : ℕ) ^ (8 * n) = 256 ^ n by rw [Nat.pow_mul]] at hX
    have hBi := hB i
    by_cases he : i = n
    · subst he
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (Nat.succ_pos _)), Nat.div_eq_of_lt hX, Nat.zero_add]; exact Nat.mod_eq_of_lt hBi
    · obtain ⟨d, rfl⟩ : ∃ d, n = i + (d + 1) := ⟨n - i - 1, by omega⟩
      rw [Nat.pow_add 256 i (d + 1), show B (i + (d + 1)) * (256 ^ i * 256 ^ (d + 1)) = B (i + (d + 1)) * 256 ^ d * 256 * 256 ^ i by rw [Nat.pow_succ]; ac_rfl, Nat.add_comm,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (Nat.succ_pos _)), Nat.add_mul_mod_self_right]
      exact digits_or hB _ i (by omega)

omit [Host] in
/-- A table's entry is a byte. -/
theorem nibbleTable_lt (m i : ℕ) : nibbleTable m i < 2 ^ 8 := by
  have key : ∀ (f : ℕ → Bool) (l : List ℕ) (x : ℕ), (∀ k ∈ l, k < 8) → x < 2 ^ 8 → l.foldl (fun r k ↦ r ||| (if f k then 1 else 0) <<< k) x < 2 ^ 8 := fun f l ↦ by
    induction l with
    | nil => exact fun _ _ h ↦ h
    | cons a l ih =>
      refine fun x hl hx ↦ ih _ (fun k hk ↦ hl k (List.mem_cons_of_mem _ hk)) (Nat.or_lt_two_pow hx ?_)
      have ha := hl a List.mem_cons_self
      rw [Nat.shiftLeft_eq]
      have : 2 ^ a ≤ 2 ^ 7 := Nat.pow_le_pow_right (Nat.succ_pos 1) (show a ≤ 7 by omega)
      split <;> omega
  exact key _ _ _ (fun k hk ↦ List.mem_range.1 hk) (by decide)

omit [Host] in
theorem outByteM_lt (mats : ℕ → ℕ → ℕ) (blk : ℕ → ℕ) (j h o : ℕ) : outByteM mats blk j h o < 2 ^ 8 := by
  have key : ∀ (l : List ℕ) (x : ℕ), x < 2 ^ 8 → l.foldl (fun acc t ↦ acc ^^^ nibbleProduct (nibbleTable (mats t o)) (groupByte blk j h t)) x < 2 ^ 8 := fun l ↦ by
    induction l with
    | nil => exact fun _ h ↦ h
    | cons a l ih => exact fun x hx ↦ ih _ (Nat.xor_lt_two_pow hx (Nat.xor_lt_two_pow (nibbleTable_lt _ _) (nibbleTable_lt _ _)))
  exact key _ _ (by decide)

omit [Host] in
/-- **The rows' words.** -/
theorem BlkJob.At.word {s0 m : MachineData} (hA : J.At s0 300 m) {h w : Nat} (hh : h < 2) (hw : w < 4800) :
    WordAt m.dmem (J.D + BitVec.ofNat 64 (38400 * h + 8 * w)) 8 (mapRowM J.mats J.blk h w) := by
  have hB : ∀ r, outByteM J.mats J.blk (w % 1600) h (8 * (w / 1600) + r) < 2 ^ 8 := fun r ↦ outByteM_lt _ _ _ _ _
  have e : mapRowM J.mats J.blk h w = (List.range 8).foldl (fun x r ↦ x ||| outByteM J.mats J.blk (w % 1600) h (8 * (w / 1600) + r) <<< (8 * r)) 0 := by
    show (if w < 3 * 1600 then _ else _) = _
    rw [ite_eq_left (by omega)]; rfl
  rw [e]
  refine wordAt_of_digits (ProverAsm.Model.KeccakGkr.Callees.foldl_or_bytes_lt _ hB 8) fun r hr ↦ ?_
  rw [add_off, show 38400 * h + 8 * w + r = 38400 * h + 12800 * (w / 1600) + 8 * (w % 1600) + r by omega, hA.out h hh _ (by omega) _ (Nat.mod_lt _ (by decide)) r hr (by omega)]
  refine congrArg some (UInt8.toNat_inj.1 ?_)
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', show (2 : ℕ) ^ 8 = 256 from rfl, digits_or hB 8 r hr]
  exact Nat.mod_eq_of_lt (hB r)

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
