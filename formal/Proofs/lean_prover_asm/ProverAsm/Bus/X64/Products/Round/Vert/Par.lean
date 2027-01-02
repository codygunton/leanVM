module

public import ProverAsm.Bus.X64.Products.Round.Vert.Serial
public import ProverAsm.Bus.X64.Products.Round.Vert.ParCuts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Kit.PathRo
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Slots.Outs
import ProverAsm.Heavy

/-!
# The vertical fold on more threads: the slots

`slots_run`: from 7685 to 7994: a block of 384 bytes for each thread, whose tags are clear. `posix_memalign` may refuse it.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build

set_option Elab.async false

@[expose] public section

/-- The tags of the first `c` slots at `q` are clear. -/
def Cleared (d : DataMem) (q : BitVec 64) (c : Nat) : Prop := ∀ w < c, WordAt d (off q (384 * w)) 8 0

end

public section

section
variable [Kraken.Labels] {env : Env} {e : Sym}

/-- `384 x`, as the code computes it. -/
theorem by384 {x : Nat} (h : e.eval env = BitVec.ofNat 64 x) : (Sym.bin .add .W64 (.bin .shl .W64 e (.lit 7)) (.bin .mul .W64 (.bin .shl .W64 e (.lit 7)) (.lit 2))).eval env = BitVec.ofNat 64 (384 * x) := by
  show BinOp.add.apply .W64 (BinOp.shl.apply .W64 (e.eval env) (BitVec.ofNat 64 7)) (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (e.eval env) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 2)) = _
  rw [h, Round.shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 7 = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_mul, Lin.mul_apply, ← BitVec.ofNat_mul, Lin.add_apply, ← BitVec.ofNat_add]
  congr 1
  omega

omit [Kraken.Labels] in
theorem quot4 {x : Nat} (hx : x < 2 ^ 52) : BinOp.apply .and .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 36028797018963964) = BitVec.ofNat 64 (4 * (x / 4)) := by
  rw [Lin.and_apply]
  refine Round.ofNat_of_toNat ?_
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), show 36028797018963964 % 2 ^ 64 = 36028797018963964 from rfl]
  have h1 := Nat.div_add_mod (x &&& 36028797018963964) 4
  have h2 : (x &&& 36028797018963964) / 4 = x / 4 % 2 ^ 53 := by
    have := @Nat.and_div_two_pow x 36028797018963964 2
    rw [show 2 ^ 2 = 4 from rfl] at this
    rw [this]
    exact Nat.and_two_pow_sub_one_eq_mod _ 53
  have h3 : (x &&& 36028797018963964) % 4 = 0 := by
    have := @Nat.and_mod_two_pow x 36028797018963964 2
    rw [show 2 ^ 2 = 4 from rfl] at this
    rw [this, show 36028797018963964 % 4 = 0 from rfl, Nat.and_zero]
  omega

end

theorem is_zero [Kraken.Labels] {env : Env} {e : Sym} {n : Nat} {b : Bool} (h : e.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hb : (SBool.cmp .eq .W64 e (.lit 0)).eval env = b) : b = decide (n = 0) := by
  have hb : CmpOp.eq.apply .W64 (e.eval env) (BitVec.ofNat 64 0) = b := hb
  rw [h] at hb
  exact cmp_eq hn (by decide) hb

theorem cleared_keep {d d' : DataMem} {q : BitVec 64} {c T : Nat} (hw : q.toNat + 384 * T < 2 ^ 64) (hc : c ≤ T) (h : Cleared d q c) (hd : ∀ x, InRange q (384 * T) x → x.toNat < q.toNat + 384 * c → d'.get? x = d.get? x) : Cleared d' q c := fun w hw' ↦ by
  refine (h w hw').of_agree fun i hi ↦ hd _ ?_ ?_
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m1 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold : List (BitVec 64 × Nat)} {d0 : DataMem} {q N : BitVec 64}

local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines

/-- **The state while the tags are cleared**, since the memory of `m1`, with `c` of them clear. -/
structure ClearAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 m1 : MachineData) (own hold : List (BitVec 64 × Nat)) (d0 : DataMem) (lines : Nat → BitVec 64 × Nat)
    (q N : BitVec 64) (σ' : RtState) (c : Nat) (m : MachineData) : Prop where
  hold : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) ((q, 384 * T) :: own) σ' m
  r13 : reg m .r13 = q
  r14 : reg m .r14 = N
  clear : Cleared m.dmem q c
  frame : FrSame m0 [] m1.dmem m.dmem
  same : OwnSame own m1.dmem m.dmem

/-- **The slots from `c` on are cleared by a walk** that writes `n` tags from the slot `c` on. -/
theorem clear_step (H : Home') {c : Nat} (A : ClearAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines q N σ' c st.data) {n : Nat} (hn : c + n ≤ T) {st1 : MachineState} (P1 : Hold' (depth m0) ((q, 384 * T) :: own) σ' st1.data) (f1 : FrSame m0 [] st.data.dmem st1.data.dmem)
    (o1 : ∀ x, ¬ scratchRet m0 S x → ¬ (q.toNat + 384 * c ≤ x.toNat ∧ x.toNat < q.toNat + 384 * (c + n)) → st1.data.dmem.get? x = st.data.dmem.get? x) (w1 : ∀ j < n, Runtime.WordAt st1.data.dmem (off q (384 * (c + j))) 8 0) (h13 : reg st1.data .r13 = q)
    (h14 : reg st1.data .r14 = N) : ClearAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines q N σ' (c + n) st1.data := by
  have hm : (q, 384 * T) ∈ (q, 384 * T) :: own := List.mem_cons_self
  have hw : q.toNat + 384 * T < 2 ^ 64 := (own_live A.hold.kept hm).2.2.2.2.2
  refine ⟨P1, h13, h14, fun w hw' ↦ ?_, A.frame.into f1 (by decide), A.same.trans fun b hb x hx ↦ o1 x (A.hold.kept.own_stk H (List.mem_cons_of_mem _ hb) hx) fun h ↦ ?_⟩
  · by_cases hc : w < c
    · exact cleared_keep hw (by omega) A.clear (fun x hx hlt ↦ o1 x (A.hold.kept.own_stk H hm hx) (by omega)) w hc
    · have := w1 (w - c) (by omega)
      rwa [show c + (w - c) = w by omega] at this
  · have hx' : InRange q (384 * T) x := (inRange_iff (show q.toNat + 384 * T ≤ 2 ^ 64 by omega)).mpr (by omega)
    have e := own_eq A.hold.kept hm (List.mem_cons_of_mem _ hb) hx' hx
    exact (List.nodup_cons.mp (own_nodup A.hold.kept)).1 (e ▸ hb)

set_option maxHeartbeats 2000000 in
/-- **The turns of four slots**, with `n + 1` turns left. -/
theorem clear4 (H : Home') (hp : Placed productsCode k) (hT : T < 2 ^ 52) (hh : ∀ b ∈ hold, b ∈ own)
    (cont : ∀ st' c, (c = T ∧ st'.pc = Host.addrOf (k + 7994) ∨ c = 4 * (T / 4) ∧ c < T ∧ st'.pc = Host.addrOf (k + 7982) ∧ reg st'.data .rcx = BitVec.ofNat 64 c ∧ reg st'.data .rax = BitVec.ofNat 64 (T % 4)) →
      ClearAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines q N σ' c st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    ∀ (n c : Nat) (st : MachineState), c + 4 * (n + 1) = 4 * (T / 4) → st.pc = Host.addrOf (k + 7971) → ClearAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines q N σ' c st.data → reg st.data .rcx = BitVec.ofNat 64 c →
      reg st.data .rdx = BitVec.ofNat 64 (4 * (T / 4)) → reg st.data .rsi = off q (384 * c) → reg st.data .rax = BitVec.ofNat 64 (T % 4) → Reaches s0 st → Eventually (step1 Host.exe) Q st := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro c st hn hpc A rcx rdx rsi rax hs
    have hm : (q, 384 * T) ∈ (q, 384 * T) :: own := List.mem_cons_self
    have hw : q.toNat + 384 * T < 2 ^ 64 := (own_live A.hold.kept hm).2.2.2.2.2
    have hnh : (q, 384 * T) ∉ hold := fun hx ↦ (List.nodup_cons.mp (own_nodup A.hold.kept)).1 (hh _ hx)
    let vs : List (BitVec 64) := [off q (384 * c), 0, BitVec.ofNat 64 c, BitVec.ofNat 64 (4 * (T / 4)), BitVec.ofNat 64 (T % 4), q, N]
    have hrs : ParW.zero4.regions (ghosts m0 vs) = frameReg m0 :: [(off q (384 * c), 1536)] := rfl
    have hr1 : (ParW.zero4.regions (ghosts m0 vs))[1]? = some (off q (384 * c), 1536) := rfl
    have hb : (off q (384 * c)).toNat = q.toNat + 384 * c := toNat_add_ofNat _ _ (by omega)
    have vn : ParW.nextS.eval (ParW.zero4.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (c + 4) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 c) = _
      rw [Lin.add_apply, ← BitVec.ofNat_add, Nat.add_comm]
    have vc : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.var 21) ParW.nextS)).eval (ParW.zero4.envAt k (ghosts m0 vs) st.data) = b → b = !decide (4 * (T / 4) = c + 4) := fun {b} h ↦ by
      have h : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (4 * (T / 4))) (ParW.nextS.eval (ParW.zero4.envAt k (ghosts m0 vs) st.data))) = b := h
      rw [← h, vn, cmp_eq (by omega) (by omega) rfl]
    have vz : (zero (.var 22)).eval (ParW.zero4.envAt k (ghosts m0 vs) st.data) = decide (T % 4 = 0) := zero_nat (n := T % 4) rfl (by omega)
    have b1 : (ParW.zero4.envAt k (ghosts m0 vs) st.data).base 1 = off q (384 * c) := base_at (i := 0) hrs rfl
    have pt : ∀ i : Nat, (Sym.ptr 1 (i : Int)).eval (ParW.zero4.envAt k (ghosts m0 vs) st.data) = off q (384 * c + i) := fun i ↦ by
      show (ParW.zero4.envAt k (ghosts m0 vs) st.data).base 1 + BitVec.ofInt 64 (i : Int) = _
      rw [b1, off, off, BitVec.add_assoc, BitVec.ofNat_add, show BitVec.ofInt 64 (i : Int) = BitVec.ofNat 64 i by simp]
    have step : ∀ {w : Want} {st1 : MachineState}, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines ((q, 384 * T) :: own) ParW.zero4 (ghosts m0 vs) k st.data w st1 → w.dead = false → w.call = false → w.wr = [] →
        w.wrR = [(1, 0, 8), (1, 384, 392), (1, 768, 776), (1, 1152, 1160)] → w.wordsR = [(1, 0, .lit 0), (1, 384, .lit 0), (1, 768, .lit 0), (1, 1152, .lit 0)] → Hold' (depth m0) ((q, 384 * T) :: own) σ' st1.data → reg st1.data .r13 = q → reg st1.data .r14 = N →
        ClearAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines q N σ' (c + 4) st1.data := fun {w st1} G hd _ h1 h2 h3 P1 h13 h14 ↦ by
      obtain ⟨-, f1, q2, -, -, wR⟩ := G.live hd
      rw [h1] at f1
      rw [h2] at q2
      rw [h3] at wR
      obtain ⟨t0, t1, t2, t3, -⟩ := wR
      refine clear_step H A (n := 4) (by omega) P1 f1 (fun x hx hn ↦ q2 x hx fun p hp' b' n' hb' ↦ ?_) (fun j hj ↦ ?_) h13 h14
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr1.symm.trans hb')) <;> rw [hb] <;> simp only <;> omega
      · have e : off q (384 * (c + j)) = off q (384 * c) + BitVec.ofNat 64 (384 * j) := by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
        rw [e]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        exacts [t0 _ _ hr1, t1 _ _ hr1, t2 _ _ hr1, t3 _ _ hr1]
    refine A.hold.walk H hp ParW.zero4_ok (bs := []) (bd := []) (fs := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H A.hold.kept hm).part (by simp only; omega) (by decide)) (List.pairwise_singleton _ _) hpc
      ⟨rsi.trans (pt 0).symm, rcx, rdx, rax, A.r13, A.r14, trivial⟩ trivial (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (q, 384 * T)) (.inr ⟨hm, hnh⟩) (fun w hw' p hp' b' n' hb' x hx ↦ ?_) hs
      ⟨fun st1 G s1 hlv ↦ ?_, fun st1 G s1 hlv ↦ ?_, fun st1 G s1 hlv ↦ ?_, trivial⟩
    · have h1 : p.1 = 1 := by
        simp only [ParW.wZero4, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' <;> rcases hp' with rfl | rfl | rfl | rfl <;> rfl
      rw [h1] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr1.symm.trans hb'))
      exact inRange_of_off (show q.toNat + 384 * T ≤ 2 ^ 64 by omega) (by omega) hx
    rotate_left
    · -- No slot is left.
      obtain ⟨a1, a2, -, a4, a5, -⟩ := (G.live rfl).2.2.2.1
      have h1 := vc G.conds.2.1
      have h2 : T % 4 = 0 := of_decide_eq_true (vz.symm.trans G.conds.1)
      have h3 : 4 * (T / 4) = c + 4 := by simpa using h1.symm
      have A1 := step G rfl rfl rfl rfl rfl (hlv rfl).1 a5 a4
      exact cont st1 (c + 4) (.inl ⟨by omega, G.stop _ rfl⟩) A1 s1
    · obtain ⟨a1, a2, -, a4, a5, -⟩ := (G.live rfl).2.2.2.1
      have h1 := vc G.conds.2.1
      have h2 : T % 4 ≠ 0 := of_decide_eq_false (vz.symm.trans G.conds.1)
      have h3 : 4 * (T / 4) = c + 4 := by simpa using h1.symm
      have A1 := step G rfl rfl rfl rfl rfl (hlv rfl).1 a5 a4
      exact cont st1 (c + 4) (.inr ⟨h3.symm, by omega, G.stop _ rfl, a2.trans vn, a1⟩) A1 s1
  · have h1 := vc G.conds.1
    have h3 : ¬ 4 * (T / 4) = c + 4 := by simpa using h1.symm
    omega
  · obtain ⟨a1, a2, a3, a4, -, a5, a6, -⟩ := (G.live rfl).2.2.2.1
    have A1 := step G rfl rfl rfl rfl rfl (hlv rfl).1 a6 a5
    exact ih (c + 4) st1 (by omega) (G.stop _ rfl) A1 (a4.trans vn) a1 ((a2.trans (pt 1536)).trans (by congr 1)) a3 s1

set_option maxHeartbeats 1000000 in
/-- **The turns of one slot**, with `n + 1` turns left: the slots from `c` on, of which `j` are done. -/
theorem clear1 (H : Home') (hp : Placed productsCode k) (hT : T < 2 ^ 52) (hh : ∀ b ∈ hold, b ∈ own) {c r : Nat} (hc : c + r = T)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 7994) → ClearAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines q N σ' T st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    ∀ (n j : Nat) (st : MachineState), j + (n + 1) = r → st.pc = Host.addrOf (k + 7989) → ClearAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines q N σ' (c + j) st.data → reg st.data .rcx = off q (384 * c) → reg st.data .rdx = BitVec.ofNat 64 (384 * j) →
      reg st.data .rax = BitVec.ofNat 64 (384 * r) → Reaches s0 st → Eventually (step1 Host.exe) Q st := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro j st hn hpc A rcx rdx rax hs
    have hm : (q, 384 * T) ∈ (q, 384 * T) :: own := List.mem_cons_self
    have hw : q.toNat + 384 * T < 2 ^ 64 := (own_live A.hold.kept hm).2.2.2.2.2
    have hnh : (q, 384 * T) ∉ hold := fun hx ↦ (List.nodup_cons.mp (own_nodup A.hold.kept)).1 (hh _ hx)
    let vs : List (BitVec 64) := [off q (384 * (c + j)), 0, off q (384 * c), BitVec.ofNat 64 (384 * j), BitVec.ofNat 64 (384 * r), q, N]
    have hrs : ParW.zero1.regions (ghosts m0 vs) = frameReg m0 :: [(off q (384 * (c + j)), 384)] := rfl
    have hr1 : (ParW.zero1.regions (ghosts m0 vs))[1]? = some (off q (384 * (c + j)), 384) := rfl
    have hb : (off q (384 * (c + j))).toNat = q.toNat + 384 * (c + j) := toNat_add_ofNat _ _ (by omega)
    have vn : (Sym.bin .add .W64 (.lit 384) (.var 21)).eval (ParW.zero1.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (384 * (j + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 384) (BitVec.ofNat 64 (384 * j)) = _
      rw [Lin.add_apply, ← BitVec.ofNat_add]
      congr 1
      omega
    have vc : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.var 22) (.bin .add .W64 (.lit 384) (.var 21)))).eval (ParW.zero1.envAt k (ghosts m0 vs) st.data) = b → b = !decide (384 * r = 384 * (j + 1)) := fun {b} h ↦ by
      have h : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (384 * r)) ((Sym.bin .add .W64 (.lit 384) (.var 21)).eval (ParW.zero1.envAt k (ghosts m0 vs) st.data))) = b := h
      rw [← h, vn, cmp_eq (by omega) (by omega) rfl]
    have step : ∀ {w : Want} {st1 : MachineState}, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines ((q, 384 * T) :: own) ParW.zero1 (ghosts m0 vs) k st.data w st1 → w.dead = false → w.wr = [] → w.wrR = [(1, 0, 8)] → w.wordsR = [(1, 0, .lit 0)] →
        Hold' (depth m0) ((q, 384 * T) :: own) σ' st1.data → reg st1.data .r13 = q → reg st1.data .r14 = N → ClearAt rt S σ T pool wp tb cell sc g m0 m1 own hold d0 lines q N σ' (c + (j + 1)) st1.data := fun {w st1} G hd h1 h2 h3 P1 h13 h14 ↦ by
      obtain ⟨-, f1, q2, -, -, wR⟩ := G.live hd
      rw [h1] at f1
      rw [h2] at q2
      rw [h3] at wR
      refine clear_step H A (n := 1) (by omega) P1 f1 (fun x hx hn ↦ q2 x hx fun p hp' b' n' hb' ↦ ?_) (fun i hi ↦ ?_) h13 h14
      · rw [List.mem_singleton.mp hp'] at hb' ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr1.symm.trans hb'))
        rw [hb]
        simp only
        omega
      · obtain rfl : i = 0 := by omega
        have := wR.1 _ _ hr1
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    refine A.hold.walk H hp ParW.zero1_ok (bs := []) (bd := []) (fs := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H A.hold.kept hm).part (by simp only; omega) (by decide)) (List.pairwise_singleton _ _) hpc
      ⟨rcx, rdx, rax, A.r13, A.r14, trivial⟩ trivial (fun _ h ↦ by cases h) trivial ⟨?_, trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (q, 384 * T)) (.inr ⟨hm, hnh⟩) (fun w hw' p hp' b' n' hb' x hx ↦ ?_) hs
      ⟨fun st1 G s1 hlv ↦ ?_, fun st1 G s1 hlv ↦ ?_, trivial⟩
    · show BinOp.apply .add .W64 (off q (384 * c)) (BitVec.ofNat 64 (384 * j)) = (ParW.zero1.envAt k (ghosts m0 vs) st.data).base 1 + BitVec.ofInt 64 0
      rw [base_at (i := 0) (r := (off q (384 * (c + j)), 384)) hrs rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, Lin.add_apply, off, off, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    · have h1 : p.1 = 1 := by
        simp only [ParW.wZero1, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl <;> rw [List.mem_singleton.mp hp']
      rw [h1] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr1.symm.trans hb'))
      exact inRange_of_off (show q.toNat + 384 * T ≤ 2 ^ 64 by omega) (by omega) hx
    rotate_left
    · obtain ⟨-, a4, a5, -⟩ := (G.live rfl).2.2.2.1
      have h1 := vc G.conds.1
      have h3 : 384 * r = 384 * (j + 1) := by simpa using h1.symm
      have A1 := step G rfl rfl rfl rfl (hlv rfl).1 a5 a4
      rw [show c + (j + 1) = T by omega] at A1
      exact cont st1 (G.stop _ rfl) A1 s1
  · have h1 := vc G.conds.1
    have h3 : ¬ 384 * r = 384 * (j + 1) := by simpa using h1.symm
    omega
  · obtain ⟨a1, a2, a3, -, a4, a5, -⟩ := (G.live rfl).2.2.2.1
    exact ih (j + 1) st1 (by omega) (G.stop _ rfl) (step G rfl rfl rfl rfl (hlv rfl).1 a5 a4) a2 (a3.trans vn) a1 s1

set_option maxHeartbeats 2000000 in
/-- **The slots** (7685 to 7994). -/
theorem slots_run (H : Home') (hp : Placed productsCode k) (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hT : T < 2 ^ 52) (hh : ∀ b ∈ hold, b ∈ own) (P : Hold' (depth m0) own σ' st.data) (hpc : st.pc = Host.addrOf (k + 7685)) (r14 : reg st.data .r14 = N) (hs : Reaches s0 st)
    (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ'' q p e, p + e = T → 1 ≤ T → q.toNat % 128 = 0 → st'.pc = Host.addrOf (k + 7994) → Hold' (depth m0) ((q, 384 * T) :: own) σ'' st'.data → reg st'.data .r13 = q → reg st'.data .r14 = N → Cleared st'.data.dmem q T → FW m0 st'.data 96 T → FW m0 st'.data 128 T →
      FW m0 st'.data 160 p → FW m0 st'.data 224 e → FW m0 st'.data 2448 (gf m0 2128).toNat → FrSame m0 [(96, 104), (128, 136), (160, 168), (224, 232), (672, 680), (2448, 2464)] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem →
      Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨p, e, hTe, h1, sTopo, tw0, tw1, tw2⟩ := topo_at H P.kept
  have hpmS : "posix_memalign" ∈ runtimeSyms := by decide
  have sGot := got_seen H P.kept hpmS
  let vs : List (BitVec 64) := [addrOf topologyLabel, gotAddr "posix_memalign"] ++ List.replicate 10 0 ++ [BitVec.ofNat 64 p, BitVec.ofNat 64 e]
  have hrs : ParW.par.regions (ghosts m0 vs) = frameReg m0 :: [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] := rfl
  have vT : ParW.thr.eval (ParW.par.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 T := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 p) = _
    rw [Lin.add_apply, ← BitVec.ofNat_add, hTe, Nat.add_comm]
  have vS : ParW.sizeS.eval (ParW.par.envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (384 * T) := by384 vT
  refine P.walk H hp ParW.par_ok (bs := []) (bd := []) (fs := []) (ms := [⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩, ⟨1, 16, 4, .lit 0⟩, ⟨2, 0, 8, .label "posix_memalign"⟩]) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _)) hpc trivial trivial (fun w hw ↦ ?_)
    ⟨rfl, rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx ↦ ?_) hs ⟨fun st1 G _ _ ↦ ?_, fun st1 G _ _ ↦ ?_, fun st1 G s1 hlv ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [sTopo, sGot]
  · rw [List.mem_singleton.mp hr]
    exact topo_got H hpmS sGot.noWrap
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · show ByteWord st.data.dmem (addrOf topologyLabel + 0#64) 8 (BitVec.ofNat 64 p)
      rw [BitVec.add_zero]
      exact .ofNat tw0
    · exact .ofNat tw1
    · exact ByteWord.of tw2 rfl
    · show ByteWord st.data.dmem (gotAddr "posix_memalign" + 0#64) 8 _
      rw [BitVec.add_zero]
      exact got_label P.kept hpmS
  · simp only [ParW.wPar, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hx
  · exfalso
    have hc : ParW.manyC.eval (ParW.par.envAt k (ghosts m0 vs) st.data) = true := G.conds.1
    rw [show ParW.manyC.eval (ParW.par.envAt k (ghosts m0 vs) st.data) = _ from above_eval (a := ParW.thr) (b := .lit 24019198012642645) (x := T) (y := 24019198012642645) vT rfl (by omega) (by decide), decide_eq_false (by omega)] at hc
    exact absurd hc (by decide)
  · exfalso
    have hc : (zero ParW.sizeS).eval (ParW.par.envAt k (ghosts m0 vs) st.data) = true := G.conds.1
    rw [zero_nat vS (by omega), decide_eq_false (by omega)] at hc
    exact absurd hc (by decide)
  obtain ⟨P1, m1'⟩ := hlv rfl
  obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
  replace f1 : FrSame m0 [(128, 136), (160, 168), (224, 232), (672, 680), (2448, 2464)] st.data.dmem st1.data.dmem := f1
  obtain ⟨-, a1, a2, a3, a4, a5, -⟩ := r1
  obtain ⟨x1, x2, x3, x4, x5, -⟩ := w1
  have o1 : OwnSame own st.data.dmem st1.data.dmem := walk_same H P.kept (fun _ ↦ fun h ↦ absurd rfl h) m1'
  have y2 : FW m0 st1.data 128 (BitVec.ofNat 64 T).toNat := by
    have h := x2
    dsimp only at h
    rwa [vT] at h
  have y5 : FW m0 st1.data 2448 (gf m0 2128).toNat := by
    have h := x5
    dsimp only at h
    rwa [show (Sym.ptr 0 ((2128 + 8 : Nat) : Int)).eval (ParW.par.envAt k (ghosts m0 vs) st.data) = gf m0 2128 from frame_ptr H hrs _] at h
  obtain ⟨g1, g2⟩ := G.stop _ rfl
  refine P1.memalign H hpm hSr g1 (o := 672) (i := 7) (n := 384 * T) (a1.trans (frame_ptr H hrs 672)) (by decide) (by rw [a2]; rfl) (by decide) (by rw [a3, vS]; exact nat64 (by omega)) (by omega) (by decide) s1 (fun st2 σ2 hx href P2 A ↦ ?_) fun st2 σ2 q0 hx hq wq P2 A ↦ ?_
  all_goals
    have t32 : ∀ {vs2 : List (BitVec 64)} {b : Bool}, ghosts m0 vs2 21 = reg st2.data .rax → ParW.errC.eval (ParW.given.envAt k (ghosts m0 vs2) st2.data) = b → b = decide ((reg st2.data .rax).setWidth 32 ≠ 0) := fun {vs2 b} hg h ↦ by
      rw [← h]
      show (!(BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (ghosts m0 vs2 21) &&& BitVec.setWidth 32 (ghosts m0 vs2 21))) == 0#32)) = _
      rw [hg, BitVec.and_self, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, decide_not]
      rfl
  · -- The allocation was refused.
    let vs2 : List (BitVec 64) := [0, 0, 0, reg st2.data .rax, N] ++ List.replicate 7 0 ++ [BitVec.ofNat 64 p, BitVec.ofNat 64 e, BitVec.ofNat 64 T]
    have hrs2 : ParW.given.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
    have bad : ∀ st', Reaches st2 st' → RefusedExit st' → Eventually (step1 Host.exe) Q st' := fun st' s' he ↦ by
      have := A.answered (fun v ↦ v.setWidth 32 ≠ 0) hx st' s'
      rw [g2] at this
      exact .done _ (stop _ (lib_stop (i := 7713) (l := "posix_memalign@GOTPCREL") (f := "posix_memalign") (by decide +kernel) rfl this he))
    have exit : ∀ {st3 : MachineState} {w : Want}, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ2 lines own ParW.given (ghosts m0 vs2) k st2.data w st3 → w.dead = false →
        w.stop = some (.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 8952) → (Reg64.rdi, Sym.lit 128) ∈ w.regs → RefusedExit st3 := fun G hd h1 h2 ↦ .inl ⟨(G.stop _ h1).1, by
      rw [mem_of_allOf (G.live hd).2.2.2.1 h2]
      show BitVec.ofNat 64 128 ≠ 0
      decide, href⟩
    have kw : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st2.data o v := fun ho h ↦ A.frame.word rfl ho h
    refine P2.walk H hp ParW.given_ok (bs := []) (bd := []) (fs := [(672, .var 20), (128, .var 32), (160, .var 30), (224, .var 31)]) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil (A.pc.trans g2) ⟨rfl, (A.regs .r12 rfl).trans a4, (A.regs .r14 rfl).trans (a5.trans r14), trivial⟩
      ⟨kw (by decide) x1, kw (by decide) y2, kw (by decide) x3, kw (by decide) x4, trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx' ↦ ?_) (Reaches.refl st2)
      ⟨fun st3 G3 s3 _ ↦ bad st3 s3 (exit G3 rfl rfl (by simp)), fun st3 G3 s3 _ ↦ bad st3 s3 (exit G3 rfl rfl (by simp)), fun st3 G3 _ _ ↦ ?_, fun st3 G3 _ _ ↦ ?_, fun st3 G3 _ _ ↦ ?_, trivial⟩
    · simp only [ParW.wGiven, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> cases hx'
    · exfalso
      have hc := is_zero (n := T) rfl (by omega) G3.conds.1
      have := of_decide_eq_true hc.symm
      omega
    · exact absurd hx (by simpa using of_decide_eq_false (t32 rfl G3.conds.2.1).symm)
    · exact absurd hx (by simpa using of_decide_eq_false (t32 rfl G3.conds.2.1).symm)
  -- The block is there.
  have hm : (q0, 384 * T) ∈ (q0, 384 * T) :: own := List.mem_cons_self
  have hq0 : q0 ≠ 0 := (own_live P2.kept hm).2.2.1
  let vs2 : List (BitVec 64) := [0, 0, q0, reg st2.data .rax, N] ++ List.replicate 7 0 ++ [BitVec.ofNat 64 p, BitVec.ofNat 64 e, BitVec.ofNat 64 T]
  have hrs2 : ParW.given.regions (ghosts m0 vs2) = frameReg m0 :: [] := rfl
  have kw : ∀ {o v : Nat}, clear [(672, 680)] o = true → o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st2.data o v := fun hc ho h ↦ A.frame.word hc ho h
  have vrest : (Sym.bin .and .W32 (.var 32) (.lit 3)).eval (ParW.given.envAt k (ghosts m0 vs2) st2.data) = BitVec.ofNat 64 (T % 4) := and32_eval (k := 2) (n := T) rfl (by decide)
  have vquot : (Sym.bin .and .W64 (.var 32) (.lit 36028797018963964)).eval (ParW.given.envAt k (ghosts m0 vs2) st2.data) = BitVec.ofNat 64 (4 * (T / 4)) := quot4 hT
  have four : ∀ {b : Bool}, ParW.fourC.eval (ParW.given.envAt k (ghosts m0 vs2) st2.data) = b → b = decide (4 ≤ T) := fun {b} h ↦ by
    have v3 : (Sym.bin .sub .W64 (.bin .add .W64 (.var 30) (.var 31)) (.lit 1)).eval (ParW.given.envAt k (ghosts m0 vs2) st2.data) = BitVec.ofNat 64 (T - 1) := by
      refine less1_eval (e := .bin .add .W64 (.var 30) (.var 31)) ?_ (by omega)
      show BinOp.apply .add .W64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 e) = _
      rw [Lin.add_apply, ← BitVec.ofNat_add, hTe]
    have h : (!CmpOp.ult.apply .W64 ((Sym.bin .sub .W64 (.bin .add .W64 (.var 30) (.var 31)) (.lit 1)).eval (ParW.given.envAt k (ghosts m0 vs2) st2.data)) (BitVec.ofNat 64 3)) = b := h
    rw [← h, v3, cmp_ult (by omega) (by decide) rfl, ← decide_not]
    exact decide_eq_decide.mpr (by omega)
  have fin : ∀ st3 : MachineState, FrSame m0 [(96, 104)] st2.data.dmem st3.data.dmem → FW m0 st3.data 96 T → OwnSame own st2.data.dmem st3.data.dmem → ∀ st4 : MachineState, st4.pc = Host.addrOf (k + 7994) → ClearAt rt S σ T pool wp tb cell sc g m0 st3.data own hold d0 lines q0 N σ2 T st4.data → Reaches s0 st4 →
      Eventually (step1 Host.exe) Q st4 := fun st3 f3 w96 o3 st4 p4 C4 s4 ↦ by
    have w : ∀ {o v : Nat}, clear [(672, 680)] o = true → clear [(96, 104)] o = true → o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st4.data o v := fun c1 c2 ho h ↦ C4.frame.word rfl ho (f3.word c2 ho (kw c1 ho h))
    have n128 : FW m0 st4.data 128 (BitVec.ofNat 64 T).toNat := w rfl rfl (by decide) y2
    have n160 : FW m0 st4.data 160 (BitVec.ofNat 64 p).toNat := w rfl rfl (by decide) x3
    have n224 : FW m0 st4.data 224 (BitVec.ofNat 64 e).toNat := w rfl rfl (by decide) x4
    rw [nat64 (by omega)] at n128 n160 n224
    exact cont st4 σ2 q0 p e hTe.symm h1 hq p4 C4.hold C4.r13 C4.r14 C4.clear (C4.frame.word rfl (by decide) w96) n128 n160 n224 (w rfl rfl (by decide) y5) ((((f1.mono (by decide)).into A.frame (by decide)).into f3 (by decide)).into C4.frame (by decide)) (((o1.trans A.blocks).trans o3).trans C4.same) s4
  have none : ∀ d, Cleared d q0 0 := fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
  -- The rest, one by one.
  have rest : ∀ st3 : MachineState, FrSame m0 [(96, 104)] st2.data.dmem st3.data.dmem → FW m0 st3.data 96 T → OwnSame own st2.data.dmem st3.data.dmem → ∀ (st4 : MachineState) (c : Nat), c < T → c = 4 * (T / 4) → st4.pc = Host.addrOf (k + 7982) → reg st4.data .rcx = BitVec.ofNat 64 c → reg st4.data .rax = BitVec.ofNat 64 (T % 4) →
      ClearAt rt S σ T pool wp tb cell sc g m0 st3.data own hold d0 lines q0 N σ2 c st4.data → Reaches s0 st4 → Eventually (step1 Host.exe) Q st4 := fun st3 f3 w96 o3 st4 c hc hc4 p4 rcx rax C4 s4 ↦ by
    let vs4 : List (BitVec 64) := [0, 0, BitVec.ofNat 64 c, 0, BitVec.ofNat 64 (T % 4), q0, N]
    have hrs4 : ParW.zeroR.regions (ghosts m0 vs4) = frameReg m0 :: [] := rfl
    refine C4.hold.walk H hp ParW.zeroR_ok (bs := []) (bd := []) (fs := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs4 (fun _ h ↦ by cases h) .nil p4 ⟨rcx, rax, C4.r13, C4.r14, trivial⟩ trivial (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl)
      (fun w hw x hx' ↦ by rw [List.mem_singleton.mp hw] at hx'; cases hx') s4 ⟨fun st5 G5 s5 hlv5 ↦ ?_, trivial⟩
    obtain ⟨P5, m5⟩ := hlv5 rfl
    obtain ⟨-, f5, -, r5, -⟩ := G5.live rfl
    replace f5 : FrSame m0 [] st4.data.dmem st5.data.dmem := f5
    obtain ⟨b1, b2, b3, -, b4, b5, -⟩ := r5
    have o5 : OwnSame ((q0, 384 * T) :: own) st4.data.dmem st5.data.dmem := walk_same H C4.hold.kept (fun _ ↦ fun h ↦ absurd rfl h) m5
    have hw4 : q0.toNat + 384 * T < 2 ^ 64 := (own_live P2.kept hm).2.2.2.2.2
    have C5 : ClearAt rt S σ T pool wp tb cell sc g m0 st3.data own hold d0 lines q0 N σ2 (c + 0) st5.data := ⟨P5, b5, b4, cleared_keep hw4 (by omega) C4.clear fun x hx' _ ↦ o5 _ hm x hx', C4.frame.into f5 (by decide), C4.same.trans (o5.sub fun _ ↦ List.mem_cons_of_mem _)⟩
    refine clear1 H hp hT hh (c := c) (r := T % 4) (by omega) (fin st3 f3 w96 o3) (T % 4 - 1) 0 st5 (by omega) (G5.stop _ rfl) C5 (b2.trans ?_) b3 (b1.trans ?_) s5
    · show BinOp.apply .add .W64 q0 (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 7)) = _
      rw [Lin.mul_apply, ← BitVec.ofNat_mul, Lin.add_apply, Lin.add_apply, ← BitVec.ofNat_add, Round.shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 7 = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_mul, off]
      congr 2
      omega
    · exact (by decide : ∀ r < 4, BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BitVec.ofNat 64 r) (BitVec.ofNat 64 7)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BitVec.ofNat 64 r) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (384 * r)) _ (Nat.mod_lt _ (by decide))
  refine P2.walk H hp ParW.given_ok (bs := []) (bd := []) (fs := [(672, .var 20), (128, .var 32), (160, .var 30), (224, .var 31)]) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil (A.pc.trans g2) ⟨rfl, (A.regs .r12 rfl).trans a4, (A.regs .r14 rfl).trans (a5.trans r14), trivial⟩
    ⟨wq, kw rfl (by decide) y2, kw rfl (by decide) x3, kw rfl (by decide) x4, trivial⟩ (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw x hx' ↦ ?_) A.reach
    ⟨fun st3 G3 s3 _ ↦ ?_, fun st3 G3 s3 _ ↦ ?_, fun st3 G3 _ _ ↦ ?_, fun st3 G3 s3 hlv3 ↦ ?_, fun st3 G3 s3 hlv3 ↦ ?_, trivial⟩
  · simp only [ParW.wGiven, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> cases hx'
  · exact absurd hx (of_decide_eq_true (t32 rfl G3.conds.1).symm)
  · exact absurd (of_decide_eq_true (zero_eval G3.conds.1).symm) hq0
  · exfalso
    have hc := is_zero (n := T) rfl (by omega) G3.conds.1
    have := of_decide_eq_true hc.symm
    omega
  · obtain ⟨P3, m3⟩ := hlv3 rfl
    obtain ⟨-, f3, -, r3, w3, -⟩ := G3.live rfl
    replace f3 : FrSame m0 [(96, 104)] st2.data.dmem st3.data.dmem := f3
    obtain ⟨b1, b2, b3, b4, -, b5, b6, -⟩ := r3
    have o3 : OwnSame ((q0, 384 * T) :: own) st2.data.dmem st3.data.dmem := walk_same H P2.kept (fun _ ↦ fun h ↦ absurd rfl h) m3
    have o3' := o3.sub fun x (hx : x ∈ own) ↦ List.mem_cons_of_mem _ hx
    have w96 : FW m0 st3.data 96 (BitVec.ofNat 64 T).toNat := w3.1
    rw [nat64 (by omega)] at w96
    have h4 := of_decide_eq_true (four G3.conds.1).symm
    refine clear4 H hp hT hh (m1 := st3.data) (fun st4 c h C4 s4 ↦ ?_) (T / 4 - 1) 0 st3 (by omega) (G3.stop _ rfl) ⟨P3, b5, b6, none _, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩ b2 (b3.trans vquot) (b4.trans (BitVec.add_zero _).symm) (b1.trans vrest) s3
    rcases h with ⟨rfl, p4⟩ | ⟨h1, h2, p4, c4, a4⟩
    · exact fin st3 f3 w96 o3' st4 p4 C4 s4
    · exact rest st3 f3 w96 o3' st4 c h2 h1 p4 c4 a4 C4 s4
  · obtain ⟨P3, m3⟩ := hlv3 rfl
    obtain ⟨-, f3, -, r3, w3, -⟩ := G3.live rfl
    replace f3 : FrSame m0 [(96, 104)] st2.data.dmem st3.data.dmem := f3
    obtain ⟨b1, b2, -, b5, b6, -⟩ := r3
    have o3 : OwnSame ((q0, 384 * T) :: own) st2.data.dmem st3.data.dmem := walk_same H P2.kept (fun _ ↦ fun h ↦ absurd rfl h) m3
    have w96 : FW m0 st3.data 96 (BitVec.ofNat 64 T).toNat := w3.1
    rw [nat64 (by omega)] at w96
    have h4 := of_decide_eq_false (four G3.conds.1).symm
    exact rest st3 f3 w96 (o3.sub fun x (hx : x ∈ own) ↦ List.mem_cons_of_mem _ hx) st3 0 (by omega) (by omega) (G3.stop _ rfl) b2 (b1.trans vrest) ⟨P3, b5, b6, none _, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩ s3

end

end

#guard_axioms slots_run

end ProverAsm.Bus.X64.Products.Vert
