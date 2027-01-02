module

public import ProverAsm.Whir.Rec.Sparse.Steps
public import ProverAsm.Whir.Rec.Sparse.Walks1
import all ProverAsm.Whir.Rec.Sparse.Walks1
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Commit.X64.Keep.Window
import ProverAsm.Heavy

/-!
# The sparse arm: the nonzeros are written (x86-64)

The loop of block `_763` (4832) writes two pairs of a position and its value a turn, block `_765` (4852) the last of an odd number. `pairW X V`: the words of the pairs. `pairs_written`: from 4832 to 4863.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (sub_nat ult_nat eq_nat add_nat mul_nat)
open ProverAsm.Whir.Rec.OpenFirst (part_ok parts_apart extra_of)
open ProverX64V3Clmul.Whir.Open (Has)
open ProverX64V3Clmul.Whir.Open.HeapWalk (shift_add)

set_option linter.unusedSectionVars false

@[expose] public section

/-- Word `i` of the pairs of the positions `X` and the values of words `V`. -/
def pairW (X V : Nat → Nat) (i : Nat) : Nat := if i % 4 = 0 then X (i / 4) else V (3 * (i / 4) + (i % 4 - 1))

end

public section

theorem pairW_pos (X V : Nat → Nat) {i j : Nat} (h : i = 4 * j) : pairW X V i = X j := by
  unfold pairW
  rw [ite_eq_left (by omega), show i / 4 = j by omega]

theorem pairW_val (X V : Nat → Nat) {i j t : Nat} (h : i = 4 * j + (t + 1)) (ht : t < 3) : pairW X V i = V (3 * j + t) := by
  unfold pairW
  rw [ite_eq_right (by omega), show i / 4 = j by omega, show i % 4 - 1 = t by omega]

/-- The address that the code makes of a base and a scaled index. -/
theorem at_index (b : BitVec 64) (i c : Nat) : BinOp.apply .add .W64 b (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 c)) = b + BitVec.ofNat 64 (i * c) := by
  rw [mul_nat]
  simp only [BinOp.apply, low_W64, ext_W64]

theorem odd_test (n : Nat) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (n % 2 = 0) := by
  have key : ∀ b : BitVec 8, CmpOp.apply .eq .W8 (ext .W8 (b &&& 1)) (BitVec.ofNat 64 0) = decide (b.toNat % 2 = 0) := by decide +kernel
  have h := key (BitVec.ofNat 8 n)
  have e : (BitVec.ofNat 8 n).toNat % 2 = n % 2 := by rw [BitVec.toNat_ofNat]; omega
  rw [e] at h
  rw [← h]
  simp only [BinOp.apply, low]
  congr 3
  apply BitVec.eq_of_toNat_eq
  simp

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 own2 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}
  {qp vp p : BitVec 64} {qc vc n : Nat} {X V : Nat → Nat}

/-- **`j` pairs are written.** -/
@[expose] def CopyAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (d1 : DataMem) (own1 own2 : List (BitVec 64 × Nat)) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (mA : MachineData) (p : BitVec 64) (n : Nat) (X V : Nat → Nat) (j : Nat) (st : MachineState) : Prop :=
  Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data ∧ StepKept m0 own2 mA st.data ∧ Has (4 * j) (pairW X V) p st.data ∧
    reg st.data .rax = p ∧ reg st.data .rcx = BitVec.ofNat 64 j ∧ reg st.data .r15 = BitVec.ofNat 64 n

/-- What the loop reads and where it writes. -/
structure CopyIn (own1 own2 own : List (BitVec 64 × Nat)) (mA : MachineData) (qp vp p : BitVec 64) (qc vc n : Nat) (X V : Nat → Nat) : Prop where
  h12 : ∀ b ∈ own1, b ∈ own2
  h2 : ∀ b ∈ own2, b ∈ own
  q : (qp, qc) ∈ own2 ∧ 8 * n ≤ qc
  v : (vp, vc) ∈ own2 ∧ 24 * n ≤ vc
  p : (p, 32 * n) ∈ own ∧ (p, 32 * n) ∉ own2
  ne : (qp, qc) ≠ (vp, vc)
  hX : Has n X qp mA
  hV : Has (3 * n) V vp mA

/-- The three regions of a turn from pair `j` on, `c` pairs. -/
theorem CopyIn.regions {mA : MachineData} (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (I : CopyIn own1 own2 own mA qp vp p qc vc n X V) {m : MachineData} (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own m)
    {j c : Nat} (hc : 0 < c) (hj : j + c ≤ n) : Extra S m0 m [(qp + BitVec.ofNat 64 (8 * j), 8 * c), (vp + BitVec.ofNat 64 (24 * j), 24 * c), (p + BitVec.ofNat 64 (32 * j), 32 * c)] := by
  have o1 := I.h2 _ I.q.1
  have o2 := I.h2 _ I.v.1
  have o3 := I.p.1
  have n1 : (qp, qc) ≠ (p, 32 * n) := fun e ↦ I.p.2 (e ▸ I.q.1)
  have n2 : (vp, vc) ≠ (p, 32 * n) := fun e ↦ I.p.2 (e ▸ I.v.1)
  have b1 := I.q.2
  have b2 := I.v.2
  have r1 : 8 * j + 8 * c ≤ qc := by omega
  have r2 : 24 * j + 24 * c ≤ vc := by omega
  have r3 : 32 * j + 32 * c ≤ 32 * n := by omega
  refine extra_of C.home hk (fun r hr ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨by show 0 < 8 * c; omega, _, o1, _, rfl, r1⟩
    · exact ⟨by show 0 < 24 * c; omega, _, o2, _, rfl, r2⟩
    · exact ⟨by show 0 < 32 * c; omega, _, o3, _, rfl, r3⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact parts_apart hk o1 o2 I.ne r1 r2 (by omega) (by omega)
    · exact parts_apart hk o1 o3 n1 r1 r3 (by omega) (by omega)
  · obtain rfl := List.mem_singleton.mp hr
    exact parts_apart hk o2 o3 n2 r2 r3 (by omega) (by omega)

/-- The words that a turn reads from pair `j` on. -/
theorem CopyIn.words {mA : MachineData} (I : CopyIn own1 own2 own mA qp vp p qc vc n X V) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own st.data) (hs : OwnSame own2 mA.dmem st.data.dmem) (j : Nat) :
    (∀ t, j + t < n → WordAt st.data.dmem (qp + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (8 * t)) 8 (BitVec.ofNat 64 (X (j + t))).toNat ∧ X (j + t) < 2 ^ 64) ∧
      ∀ t, 3 * j + t < 3 * n → WordAt st.data.dmem (vp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 (8 * t)) 8 (BitVec.ofNat 64 (V (3 * j + t))).toNat ∧ V (3 * j + t) < 2 ^ 64 := by
  have b2 : 8 * (3 * n) ≤ vc := by have := I.v.2; omega
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := rd_word hk (I.h2 _ I.q.1) (has_keep I.hX hs I.q.1 I.q.2) I.q.2 (i := j) (j := t) ht
    have l : X (j + t) < 2 ^ 64 := h.2 ▸ wordOf_lt_pow _ _ 8
    rw [nat64 l]
    exact ⟨h, l⟩
  · have h := rd_word hk (I.h2 _ I.v.1) (has_keep I.hV hs I.v.1 b2) b2 (i := 3 * j) (j := t) ht
    have l : V (3 * j + t) < 2 ^ 64 := h.2 ▸ wordOf_lt_pow _ _ 8
    rw [nat64 l]
    rw [show 8 * (3 * j) = 24 * j by omega] at h
    exact ⟨h, l⟩

/-- **After a turn** of `c` pairs, whose words region 3 has. -/
theorem CopyIn.step {mA : MachineData} (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (I : CopyIn own1 own2 own mA qp vp p qc vc n X V) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data)
    (hs : StepKept m0 own2 mA st.data) {j c : Nat} (hc : 0 < c) (hj : j + c ≤ n) (hP : Has (4 * j) (pairW X V) p st.data) {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} {st' : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st')
    (hA : WideAt m0 recFrame [(qp + BitVec.ofNat 64 (8 * j), 8 * c), (vp + BitVec.ofNat 64 (24 * j), 24 * c), (p + BitVec.ofNat 64 (32 * j), 32 * c)] A g) (hsp : lf.S.reg .rsp = some (.ptr 0 8))
    (hw : writesWithin lf.S [(3, 0, 32 * c)] = true) (hv : ∀ t < 4 * c, WordAt st'.data.dmem (p + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (8 * t)) 8 (pairW X V (4 * j + t))) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st'.data ∧ StepKept m0 own2 mA st'.data ∧ Has (4 * (j + c)) (pairW X V) p st'.data ∧ ∀ r {v : Sym}, lf.S.reg r = some v → reg st'.data r = v.eval (A.envAt k g st.data) := by
  have hp : 32 * j + 32 * c ≤ 32 * n := by omega
  obtain ⟨hM1, f1, o1, -, rg, -, hw⟩ := C.endW hM hl (I.regions C hM.kept hc hj) hA I.h12 I.h2 recFrame 8 hsp (by omega) [(3, 0, 32 * c)] hw fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact .inr ⟨2, _, rfl, rfl, Nat.le_refl _, _, I.p.1, I.p.2, fun q hq ↦ (part_ok hM.kept I.p.1 (o := 32 * j) (n := 32 * c) hp (by omega)).2.2.2.2 q hq⟩
  have e0 : frOf [(3, 0, 32 * c)] = [] := rfl
  rw [e0, List.append_nil] at hM1
  rw [e0] at f1
  have e1 : 32 * j = 8 * (4 * j) := by omega
  have e2 : 32 * c = 8 * (4 * c) := by omega
  have := C.grow hM.kept I.p.1 (a := 4 * j) (c := 4 * c) (i := 2) (es := [(qp + BitVec.ofNat 64 (8 * j), 8 * c), (vp + BitVec.ofNat 64 (24 * j), 24 * c), (p + BitVec.ofNat 64 (32 * j), 32 * c)]) hP (by show 8 * (4 * j + 4 * c) ≤ 32 * n; omega) (by omega) (by show some _ = some _; rw [e1, e2]) (by rw [← e2]; exact hw) (by rw [← e1]; exact hv)
  rw [← Nat.mul_add] at this
  exact ⟨hM1, hs.trans ⟨f1, o1⟩, this, rg⟩

/-- **The last of an odd number of pairs** (4852). -/
theorem copy_last {mA : MachineData} (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (I : CopyIn own1 own2 own mA qp vp p qc vc n X V) (ws : Ws m0 [(40, vp.toNat), (200, qp.toNat)] mA) {j : Nat} (hj : j + 1 = n)
    (h : CopyAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 own2 σ' lines own L mA p n X V j st) (hpc : st.pc = Host.addrOf (k + 4852)) (hr : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st'.data → StepKept m0 own2 mA st'.data → Has (4 * n) (pairW X V) p st'.data → reg st'.data .rax = p → reg st'.data .r15 = BitVec.ofNat 64 n →
      st'.pc = Host.addrOf (k + 4863) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hM, hs, hP, rax, rcx, r15⟩ := h
  have ws' := ws.keep hs.1 rfl
  obtain ⟨hX, hV⟩ := I.words hM.kept hs.2 j
  have x0 := hX 0 (by omega)
  have v0 := hV 0 (by omega)
  have v1 := hV 1 (by omega)
  have v2 := hV 2 (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8))
    [qp + BitVec.ofNat 64 (8 * j), vp + BitVec.ofNat 64 (24 * j), p + BitVec.ofNat 64 (32 * j), BitVec.ofNat 64 j, p, vp, qp, BitVec.ofNat 64 (X (j + 0)), BitVec.ofNat 64 (V (3 * j + 0)), BitVec.ofNat 64 (V (3 * j + 1)), BitVec.ofNat 64 (V (3 * j + 2))]
  refine C.go hM hpc hr vE (A := aE) (g := g) (es := [(qp + BitVec.ofNat 64 (8 * j), 8 * 1), (vp + BitVec.ofNat 64 (24 * j), 24 * 1), (p + BitVec.ofNat 64 (32 * j), 32 * 1)]) rfl (I.regions C hM.kept (c := 1) (by decide) (by omega)) ⟨.inl rfl, .inr (.inr rcx), .inr (.inr rax), trivial⟩
    ⟨⟨rfl, .inl ⟨rfl, by decide, ws'.get (o := 40) (v := vp.toNat) (by simp)⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, ws'.get (o := 200) (v := qp.toNat) (by simp)⟩⟩, ⟨rfl, .inr ⟨0, _, rfl, rfl, x0.1⟩⟩,
      ⟨rfl, .inr ⟨1, _, rfl, rfl, v0.1⟩⟩, ⟨rfl, .inr ⟨1, _, rfl, rfl, v1.1⟩⟩, ⟨rfl, .inr ⟨1, _, rfl, rfl, v2.1⟩⟩, trivial⟩
    ⟨trivial, trivial⟩ ⟨fun s1 h1 hr1 ↦ ?_, trivial⟩ (aliases := ⟨⟨0, _, rfl, rfl, ?_⟩, ⟨2, _, rfl, rfl, ?_⟩, ⟨1, _, rfl, rfl, ?_⟩, trivial⟩)
  · obtain ⟨hM1, hs1, hP1, rg⟩ := I.step C hM hs (c := 1) (by decide) (by omega) hP h1 rfl rfl (by decide +kernel) fun t ht ↦ by
      have hb : (aE.regions g)[3]? = some (p + BitVec.ofNat 64 (32 * j), 32) := rfl
      match t, ht with
      | 0, _ => rw [pairW_pos X V (i := 4 * j + 0) (j := j + 0) rfl, ← nat64 x0.2]; exact leaf_word h1.1 (r := 3) (o := 0) (v := .var 25) (by decide +kernel) hb
      | 1, _ => rw [pairW_val X V (j := j) (t := 0) rfl (by decide), ← nat64 v0.2]; exact leaf_word h1.1 (r := 3) (o := 8) (v := .var 26) (by decide +kernel) hb
      | 2, _ => rw [pairW_val X V (j := j) (t := 1) rfl (by decide), ← nat64 v1.2]; exact leaf_word h1.1 (r := 3) (o := 16) (v := .var 27) (by decide +kernel) hb
      | 3, _ => rw [pairW_val X V (j := j) (t := 2) rfl (by decide), ← nat64 v2.2]; exact leaf_word h1.1 (r := 3) (o := 24) (v := .var 28) (by decide +kernel) hb
    rw [hj] at hP1
    exact cont s1 hM1 hs1 hP1 (rg .rax rfl) ((rg .r15 rfl).trans r15) h1.2.2 hr1
  · exact (at_index qp j 8).trans (by rw [Nat.mul_comm]; exact (BitVec.add_zero _).symm)
  · refine (show _ = BinOp.apply .add .W64 p (BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 5)) from rfl).trans ?_
    rw [shl_nat j (by decide), Nat.mul_comm]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  · refine (show _ = BinOp.apply .add .W64 vp (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) from rfl).trans ?_
    rw [mul_nat, add_nat, at_index, show (j + j * 2) * 8 = 24 * j by omega]
    exact (BitVec.add_zero _).symm

/-- **The nonzeros are written**: from 4832, `j` pairs before, to 4863. -/
theorem pairs_written {mA : MachineData} (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (I : CopyIn own1 own2 own mA qp vp p qc vc n X V) (ws : Ws m0 [(40, vp.toNat), (200, qp.toNat)] mA) (hn : n < 2 ^ 20)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st'.data → StepKept m0 own2 mA st'.data → Has (4 * n) (pairW X V) p st'.data → reg st'.data .rax = p → reg st'.data .r15 = BitVec.ofNat 64 n →
      st'.pc = Host.addrOf (k + 4863) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (r : Nat) {j : Nat} {st : MachineState}, 2 * j + 2 * r = 2 * (n / 2) → 0 < r → CopyAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 own2 σ' lines own L mA p n X V (2 * j) st →
      reg st.data .rdx = BitVec.ofNat 64 (2 * (n / 2)) → reg st.data .rsi = p + BitVec.ofNat 64 (32 * (2 * j)) + BitVec.ofNat 64 40 → reg st.data .rdi = vp + BitVec.ofNat 64 (24 * (2 * j)) → reg st.data .r9 = qp →
      st.pc = Host.addrOf (k + 4832) → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  intro r
  induction r with
  | zero => intro _ _ _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ r ih => ?_
  intro j st hj _ h rdx rsi rdi r9 hpc hr
  obtain ⟨hM, hs, hP, rax, rcx, r15⟩ := h
  obtain ⟨hX, hV⟩ := I.words hM.kept hs.2 (2 * j)
  have x0 := hX 0 (by omega)
  have x1 := hX 1 (by omega)
  have v0 := hV 0 (by omega)
  have v1 := hV 1 (by omega)
  have v2 := hV 2 (by omega)
  have v3 := hV 3 (by omega)
  have v4 := hV 4 (by omega)
  have v5 := hV 5 (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8))
    [qp + BitVec.ofNat 64 (8 * (2 * j)), vp + BitVec.ofNat 64 (24 * (2 * j)), p + BitVec.ofNat 64 (32 * (2 * j)), BitVec.ofNat 64 (2 * j), BitVec.ofNat 64 (2 * (n / 2)), qp, BitVec.ofNat 64 (X (2 * j + 0)), BitVec.ofNat 64 (X (2 * j + 1)),
      BitVec.ofNat 64 (V (3 * (2 * j) + 0)), BitVec.ofNat 64 (V (3 * (2 * j) + 1)), BitVec.ofNat 64 (V (3 * (2 * j) + 2)), BitVec.ofNat 64 (V (3 * (2 * j) + 3)), BitVec.ofNat 64 (V (3 * (2 * j) + 4)), BitVec.ofNat 64 (V (3 * (2 * j) + 5))]
  have step : ∀ {lf : Leaf} {s1 : MachineState}, lf.Holds (aD.envAt k g st.data) k s1 → lf.S.reg .rsp = some (.ptr 0 8) → writesWithin lf.S [(3, 0, 32 * 2)] = true →
      (hasWord aD lf.S 3 0 (.var 24) && hasWord aD lf.S 3 8 (.var 26) && hasWord aD lf.S 3 16 (.var 27) && hasWord aD lf.S 3 24 (.var 28) && hasWord aD lf.S 3 32 (.var 25) && hasWord aD lf.S 3 40 (.var 29) &&
        hasWord aD lf.S 3 48 (.var 30) && hasWord aD lf.S 3 56 (.var 31)) = true →
      Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L s1.data ∧ StepKept m0 own2 mA s1.data ∧ Has (4 * (2 * j + 2)) (pairW X V) p s1.data ∧ ∀ r {v : Sym}, lf.S.reg r = some v → reg s1.data r = v.eval (aD.envAt k g st.data) := by
    intro lf s1 h1 a1 a2 a3
    simp only [Bool.and_eq_true] at a3
    obtain ⟨⟨⟨⟨⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩ := a3
    refine I.step C hM hs (c := 2) (by decide) (by omega) hP h1 rfl a1 a2 fun t ht ↦ ?_
    have hb : (aD.regions g)[3]? = some (p + BitVec.ofNat 64 (32 * (2 * j)), 64) := rfl
    match t, ht with
    | 0, _ => rw [pairW_pos X V (i := 4 * (2 * j) + 0) (j := 2 * j + 0) rfl, ← nat64 x0.2]; exact leaf_word h1.1 w0 hb
    | 1, _ => rw [pairW_val X V (j := 2 * j) (t := 0) rfl (by decide), ← nat64 v0.2]; exact leaf_word h1.1 w1 hb
    | 2, _ => rw [pairW_val X V (j := 2 * j) (t := 1) rfl (by decide), ← nat64 v1.2]; exact leaf_word h1.1 w2 hb
    | 3, _ => rw [pairW_val X V (j := 2 * j) (t := 2) rfl (by decide), ← nat64 v2.2]; exact leaf_word h1.1 w3 hb
    | 4, _ => rw [pairW_pos X V (i := 4 * (2 * j) + 4) (j := 2 * j + 1) rfl, ← nat64 x1.2]; exact leaf_word h1.1 w4 hb
    | 5, _ => rw [pairW_val X V (i := 4 * (2 * j) + 5) (j := 2 * j + 1) (t := 0) rfl (by decide), show 3 * (2 * j + 1) + 0 = 3 * (2 * j) + 3 by omega, ← nat64 v3.2]; exact leaf_word h1.1 w5 hb
    | 6, _ => rw [pairW_val X V (i := 4 * (2 * j) + 6) (j := 2 * j + 1) (t := 1) rfl (by decide), show 3 * (2 * j + 1) + 1 = 3 * (2 * j) + 4 by omega, ← nat64 v4.2]; exact leaf_word h1.1 w6 hb
    | 7, _ => rw [pairW_val X V (i := 4 * (2 * j) + 7) (j := 2 * j + 1) (t := 2) rfl (by decide), show 3 * (2 * j + 1) + 2 = 3 * (2 * j) + 5 by omega, ← nat64 v5.2]; exact leaf_word h1.1 w7 hb
  have ecx : BinOp.apply .add .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 (2 * j)) = BitVec.ofNat 64 (2 * j + 2) := by rw [add_nat, Nat.add_comm]
  -- Whether the loop ends.
  have more : ∀ {b : Bool}, (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (2 * (n / 2))) (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 (2 * j)))) = b → (b = true ↔ 0 < r) := fun h ↦ by
    rw [ecx, eq_nat (by omega) (by omega)] at h
    rw [← h]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have odd : ∀ {b : Bool}, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st.data .r15) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b → (b = true ↔ n % 2 = 0) := fun h ↦ by
    rw [r15, odd_test] at h
    rw [← h]
    exact decide_eq_true_iff
  refine C.go hM hpc hr vD (A := aD) (g := g) (es := [(qp + BitVec.ofNat 64 (8 * (2 * j)), 8 * 2), (vp + BitVec.ofNat 64 (24 * (2 * j)), 24 * 2), (p + BitVec.ofNat 64 (32 * (2 * j)), 32 * 2)]) rfl (I.regions C hM.kept (c := 2) (by decide) (by omega))
    ⟨.inl rfl, .inr (.inr rcx), .inr (.inr rdx), .inr (.inr r9), .inr (.inr rsi), .inr (.inr (rdi.trans (BitVec.add_zero _).symm)), trivial⟩
    ⟨⟨rfl, .inr ⟨0, _, rfl, rfl, x0.1⟩⟩, ⟨rfl, .inr ⟨0, _, rfl, rfl, x1.1⟩⟩, ⟨rfl, .inr ⟨1, _, rfl, rfl, v0.1⟩⟩, ⟨rfl, .inr ⟨1, _, rfl, rfl, v1.1⟩⟩, ⟨rfl, .inr ⟨1, _, rfl, rfl, v2.1⟩⟩, ⟨rfl, .inr ⟨1, _, rfl, rfl, v3.1⟩⟩,
      ⟨rfl, .inr ⟨1, _, rfl, rfl, v4.1⟩⟩, ⟨rfl, .inr ⟨1, _, rfl, rfl, v5.1⟩⟩, trivial⟩
    ⟨trivial, trivial, trivial, trivial⟩ ⟨fun s1 h1 hr1 ↦ ?_, fun s1 h1 hr1 ↦ ?_, fun s1 h1 hr1 ↦ ?_, trivial⟩ (aliases := ⟨⟨0, _, rfl, rfl, ?_⟩, trivial⟩)
  · obtain ⟨a1, a2, a3, rg⟩ := step h1 rfl (by decide +kernel) (by decide +kernel)
    have hm := (more h1.2.1.1).mp rfl
    refine ih (j := j + 1) (by omega) hm ⟨a1, a2, a3, (rg .rax rfl).trans rax, (rg .rcx rfl).trans ecx, (rg .r15 rfl).trans r15⟩ (rg .rdx rfl) ((rg .rsi rfl).trans ?_) ((rg .rdi rfl).trans ?_) (rg .r9 rfl) h1.2.2 hr1
    · show p + BitVec.ofNat 64 (32 * (2 * j)) + BitVec.ofInt 64 104 = _
      rw [show BitVec.ofInt 64 104 = BitVec.ofNat 64 104 from rfl, shift_add, shift_add]
      congr 2
    · show vp + BitVec.ofNat 64 (24 * (2 * j)) + BitVec.ofInt 64 48 = _
      rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, shift_add]
      congr 2
  · obtain ⟨a1, a2, a3, rg⟩ := step h1 rfl (by decide +kernel) (by decide +kernel)
    have he := (odd h1.2.1.1).mp rfl
    have hm := mt (more h1.2.1.2.1).mpr (by decide)
    rw [show 2 * j + 2 = n by omega] at a3
    exact cont s1 a1 a2 a3 ((rg .rax rfl).trans rax) ((rg .r15 rfl).trans r15) h1.2.2 hr1
  · obtain ⟨a1, a2, a3, rg⟩ := step h1 rfl (by decide +kernel) (by decide +kernel)
    have he := mt (odd h1.2.1.1).mpr (by decide)
    have hm := mt (more h1.2.1.2.1).mpr (by decide)
    exact copy_last C I ws (by omega) ⟨a1, a2, a3, (rg .rax rfl).trans rax, (rg .rcx rfl).trans ecx, (rg .r15 rfl).trans r15⟩ h1.2.2 hr1 cont
  · exact (at_index qp (2 * j) 8).trans (by rw [Nat.mul_comm]; exact (BitVec.add_zero _).symm)

end

#guard_axioms copy_last
#guard_axioms pairs_written

end

end ProverAsm.Whir.Rec.Sparse
