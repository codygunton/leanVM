module

public import ProverAsm.Whir.Rec.Zero.LayBlocks
public import ProverAsm.Whir.Rec.Zero.LaneWalks
import all ProverAsm.Whir.Rec.Zero.LaneWalks
import ProverAsm.Whir.Rec.Zero.LayArith
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Commit.Part1
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# The loop that fills the vector of the lanes (x86-64)

`LaneAt`: an element of the vector: the lane's weight, the address of its words, their number in eights. `lanes_loop`: the loop, two lanes a turn. `lane_last`: the last lane of an odd number.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Element `l` of the vector of the lanes** at `v`, for lanes of `N` words from `sb` on: `x` is its weight. -/
def LaneAt (d : DataMem) (v sb : BitVec 64) (N : Nat) (x : E) (l : Nat) : Prop :=
  EAt d (off v (40 * l)) x ∧ UsizeAt d (off v (40 * l + 24)) (off sb (8 * (l * N))).toNat ∧ UsizeAt d (off v (40 * l + 32)) (N / 8)

end

public section

theorem eat_words {m m' : MachineData} {v s : BitVec 64} {x : E} (hs : EAt m.dmem s x) (h : ∀ j < 3, WordAt m'.dmem (off v (8 * j)) 8 (wordOf m.dmem (off s (8 * j)) 8)) : EAt m'.dmem v x := by
  have hl : x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes x
  have hm : ∀ j < 3, Mapped m.dmem (off s (8 * j)) 8 := fun j hj i hi ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hs (8 * j + i) (by omega)]
    rfl
  have hw : ∀ i < 24, m'.dmem.get? (v + BitVec.ofNat 64 i) = m.dmem.get? (s + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h1 := word_self (hm (i / 8) (by omega))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt _ _)] at h1
    have h2 := h1.byte (i := i % 8) (by omega)
    have h3 := (h (i / 8) (by omega)).byte (i := i % 8) (by omega)
    have e : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, e] at h2 h3
    rw [h2, h3]
  exact fun i hi ↦ (hw i (by omega)).trans (hs i hi)

theorem LaneAt.keep {d d' : DataMem} {v sb : BitVec 64} {N l : Nat} {x : E} (h : LaneAt d v sb N x l) (he : Eqs d d' (off v (40 * l)) 40) : LaneAt d' v sb N x l := by
  have e1 := he.sub (o := 24) (k := 8) (by decide)
  have e2 := he.sub (o := 32) (k := 8) (by decide)
  rw [off_off] at e1 e2
  exact ⟨(he.mono (k := 24) (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h.1, e1.usize h.2.1, e2.usize h.2.2⟩

theorem off_add (x : BitVec 64) (i j : Nat) : BinOp.apply .add .W64 (off x i) (BitVec.ofNat 64 j) = off x (i + j) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact off_off x i j

/-- **An element is there**: the weight's three words, the address and the number. -/
theorem lane_mk {m m' : MachineData} {v s sb : BitVec 64} {x : E} {N l : Nat} (hN : N < 2 ^ 64) (hs : EAt m.dmem s x) (h0 : WordAt m'.dmem (off (off v (40 * l)) 0) 8 (wordOf m.dmem (off s 0) 8)) (h1 : WordAt m'.dmem (off (off v (40 * l)) 8) 8 (wordOf m.dmem (off s 8) 8))
    (h2 : WordAt m'.dmem (off (off v (40 * l)) 16) 8 (wordOf m.dmem (off s 16) 8)) (h3 : WordAt m'.dmem (off (off v (40 * l)) 24) 8 (off sb (8 * (l * N))).toNat) (h4 : WordAt m'.dmem (off (off v (40 * l)) 32) 8 (N / 8)) : LaneAt m'.dmem v sb N x l := by
  rw [off_off] at h3 h4
  refine ⟨eat_words hs fun j hj ↦ ?_, ProverAsm.Bus.X64.usizeAt_of_wordAt h3 (BitVec.isLt _), ProverAsm.Bus.X64.usizeAt_of_wordAt h4 (by omega)⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases e with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

/-- The address of a lane's words, as the code computes it. -/
theorem lane_addr (sb : BitVec 64) (l N : Nat) : BinOp.apply .add .W64 sb (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 l) (BitVec.ofNat 64 N)) (BitVec.ofNat 64 8)) = off sb (8 * (l * N)) := by
  rw [mul_nat64, mul_nat64]
  have := off_add sb 0 (l * N * 8)
  rw [show off sb 0 = sb from BitVec.add_zero sb] at this
  rw [this]
  congr 1
  omega

/-- The same for the places of lane `i` in the two vectors. -/
theorem place_addr (x : BitVec 64) (i c : Nat) : BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 c))) (BitVec.ofNat 64 8)) = off x ((i + i * c) * 8) := by
  rw [mul_nat64, add_nat64, mul_nat64]
  have := off_add x 0 ((i + i * c) * 8)
  rwa [show off x 0 = x from BitVec.add_zero x, Nat.zero_add] at this

theorem even_eval : ∀ n < 65, BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 288230376151711742) = BitVec.ofNat 64 (2 * (n / 2)) := by decide +kernel
theorem odd_eval : ∀ n < 65, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (n % 2 = 0) := by decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}
  {v wb sb : BitVec 64} {cw n N : Nat} {wt : Nat → E}

local notation "Mid'" => Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L

/-- **The lanes are all there** (directive 1895). -/
@[expose] def LanesDone (v sb : BitVec 64) (n N : Nat) (wt : Nat → E) (k : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1895) ∧ reg st.data .rax = BitVec.ofNat 64 n ∧ reg st.data .rcx = v ∧ reg st.data .rbp = BitVec.ofNat 64 N ∧ ∀ l < n, LaneAt st.data.dmem v sb N (wt l) l

/-- What a walk that writes `r` bytes at byte `o` of the vector leaves. -/
theorem lanes_out {st st' : MachineState} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own st.data) (hv : (v, 40 * n) ∈ own) {i r : Nat} (hi : 40 * i + r ≤ 40 * n)
    (hx : ∀ q, ¬ scratchRet m0 S q → ¬ ((off v (40 * i)).toNat + 0 ≤ q.toNat ∧ q.toNat < (off v (40 * i)).toNat + r) → st'.data.dmem.get? q = st.data.dmem.get? q) {l : Nat} (hl : l < i) (hr : 0 < r) {x : E}
    (h : LaneAt st.data.dmem v sb N x l) : LaneAt st'.data.dmem v sb N x l := by
  have hw : v.toNat + 40 * n ≤ 2 ^ 64 := (hk.la.2.2 _ (hk.own.live _ hv)).2.1
  refine h.keep fun j hj ↦ ?_
  obtain ⟨-, -, -, h4⟩ := part H hk hv (o := 40 * l) (n := 40) (by show 40 * l + 40 ≤ 40 * n; omega)
  refine hx _ (h4 _ (inRange_lt' hj)) fun hx ↦ ?_
  have e1 : (off v (40 * i)).toNat = v.toNat + 40 * i := toNat_add_ofNat _ _ (by omega)
  have e2 : (off v (40 * l) + BitVec.ofNat 64 j).toNat = v.toNat + 40 * l + j := by
    rw [toNat_add_ofNat _ _ (by rw [off, toNat_add_ofNat _ _ (by omega)]; omega), off, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The last lane** of an odd number (directive 1883). -/
theorem lane_last (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (hv : (v, 40 * n) ∈ own) (hv1 : (v, 40 * n) ∉ own1)
    (hw : (wb, cw) ∈ own1) (hcw : 24 * n ≤ cw) (hwt : ∀ l < n, EAt d1 (off wb (24 * l)) (wt l)) {i : Nat} (hi : i + 1 = n) {st : MachineState} (hM : Mid' st.data) (hpc : st.pc = Host.addrOf (k + 1883)) (hr : Reaches s0 st)
    (rsi : reg st.data .rsi = BitVec.ofNat 64 i) (r15 : reg st.data .r15 = wb) (rcx : reg st.data .rcx = v) (r12 : reg st.data .r12 = sb) (rbp : reg st.data .rbp = BitVec.ofNat 64 N) (rdx : reg st.data .rdx = BitVec.ofNat 64 (N / 8)) (rax : reg st.data .rax = BitVec.ofNat 64 n)
    (hN : N < 2 ^ 64) (hL : ∀ l < i, LaneAt st.data.dmem v sb N (wt l) l) (cont : ∀ st', Mid' st'.data → LanesDone v sb n N wt k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  have hk := hM.kept
  have hwo := hM.sub _ hw
  have hne : (wb, cw) ≠ (v, 40 * n) := fun h ↦ hv1 (h ▸ hw)
  have hE1 := extra_one H hk hwo (o := 24 * i) (n := 24) (by decide) (by show _ ≤ cw; omega)
  have hE2 := extra_one H hk hv (o := 40 * i) (n := 40) (by decide) (by show _ ≤ 40 * n; omega)
  have hE := hE1.cons hE2 fun r' hr' ↦ by
    obtain rfl := List.mem_singleton.mp hr'
    exact parts_apart H hk hwo hv hne (n := 24) (n' := 40) (by decide) (by decide) (by show _ ≤ cw; omega) (by show _ ≤ 40 * n; omega)
  have hsrc : EAt st.data.dmem (off wb (24 * i)) (wt i) := ((Eqs.ofOwn hM.same (.inr ⟨_, hw, rfl, hcw⟩)).sub (o := 24 * i) (k := 24) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) (hwt i (by omega))
  let src : Nat → BitVec 64 := fun j ↦ BitVec.ofNat 64 (wordOf st.data.dmem (off (off wb (24 * i)) (8 * j)) 8)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [off wb (24 * i), off v (40 * i), BitVec.ofNat 64 i, wb, v, sb, BitVec.ofNat 64 N, BitVec.ofNat 64 (N / 8), BitVec.ofNat 64 n, src 0, src 1, src 2]
  have hA : WideAt m0 recFrame [(off wb (24 * i), 24), (off v (40 * i), 40)] atF5 g := rfl
  have b1 : (atF5.envAt k g st.data).base 1 = off wb (24 * i) := wide_base' (i := 0) hA rfl
  have b2 : (atF5.envAt k g st.data).base 2 = off v (40 * i) := wide_base' (i := 1) hA rfl
  have hmp := (hE1.map _ List.mem_cons_self).1
  refine seg_walk H hS hp hk wF5 hA hE hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr ⟨fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atF5, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rsi)
    · exact .inr (.inr r15)
    · exact .inr (.inr rcx)
    · exact .inr (.inr r12)
    · exact .inr (.inr rbp)
    · exact .inr (.inr rdx)
    · exact .inr (.inr rax)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
    have hj := List.mem_range.mp hj
    refine ⟨rfl, .inr ⟨0, _, rfl, rfl, ?_⟩⟩
    have h1 : WordAt st.data.dmem (off (off wb (24 * i)) (8 * j)) 8 (src j).toNat := word_self fun t ht ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hmp (8 * j + t) (by show _ < 24; omega)
    have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases e with rfl | rfl | rfl <;> exact h1
  · simp only [atF5, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine ⟨0, _, rfl, rfl, ?_⟩
      rw [ofInt0, show 24 * i = (i + i * 2) * 8 by omega]
      exact place_addr wb i 2
    · refine ⟨1, _, rfl, rfl, ?_⟩
      rw [ofInt0, show 40 * i = (i + i * 4) * 8 by omega]
      exact place_addr v i 4
  have hin : ∀ q, InRange (off v (40 * i)) 40 q → InRange v (40 * n) q := (part H hk hv (o := 40 * i) (n := 40) (by show _ ≤ 40 * n; omega)).2.2.1
  obtain ⟨M1, -, g1, -⟩ := seg_leaf H hAr hS hk hA hE hM.sub hl (f' := recFrame) (o := 8) (lim := [(2, 0, 40)]) rfl (by omega) (by decide +kernel) fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inr ⟨1, _, rfl, rfl, Nat.le_refl _, _, hv, hv1, hin⟩
  obtain ⟨-, -, hx⟩ := wide_leaf H hAr hk (by decide) hS hA hE hl (f' := recFrame) (o := 8) (lim := [(2, 0, 40)]) rfl (by omega) (by decide +kernel) fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inr ⟨1, _, rfl, rfl, Nat.le_refl _, fun q hq ↦ .inr ⟨_, hv, hin q hq⟩⟩
  have hx' : ∀ q, ¬ scratchRet m0 S q → ¬ ((off v (40 * i)).toNat + 0 ≤ q.toNat ∧ q.toNat < (off v (40 * i)).toNat + 40) → s1.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ hx q h1 fun p hp' j r e1 e2 ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    obtain rfl : j = 1 := by simp only at e1; omega
    cases e2
    exact h2
  have wd : ∀ {o : Nat} {y : Sym}, hasWord atF5 wF5.S0 2 o y = true → WordAt s1.data.dmem (off v (40 * i) + BitVec.ofNat 64 o) 8 (y.eval (atF5.envAt k g st.data)).toNat := fun h ↦ wide_word (r := (off v (40 * i), 40)) hA hl (i := 1) h rfl
  have M := hM.trans_keep M1
  rw [show frOf [(2, 0, 40)] = [] from rfl, List.append_nil] at M
  refine cont s1 M ⟨hl.2.2, (g1 .rax rfl).trans rfl, g1 .rcx rfl, g1 .rbp rfl, fun l hl' ↦ ?_⟩ r1
  by_cases hli : l < i
  · exact lanes_out H hk hv (by omega) hx' hli (by decide) (hL l hli)
  obtain rfl : l = i := by omega
  have hwn : ∀ o, (BitVec.ofNat 64 (wordOf st.data.dmem (off (off wb (24 * l)) o) 8)).toNat = wordOf st.data.dmem (off (off wb (24 * l)) o) 8 := fun o ↦ nat64 (wordOf_lt _ _)
  have v0 := wd (o := 0) (y := .var 27) (by decide +kernel)
  have v1 := wd (o := 8) (y := .var 28) (by decide +kernel)
  have v2 := wd (o := 16) (y := .var 29) (by decide +kernel)
  have v3 := wd (o := 24) (y := .bin .add .W64 (.var 23) (.bin .mul .W64 (.bin .mul .W64 (.var 20) (.var 24)) (.lit 8))) (by decide +kernel)
  have v4 := wd (o := 32) (y := .var 25) (by decide +kernel)
  rw [show (Sym.var 27).eval (atF5.envAt k g st.data) = src 0 from rfl, hwn] at v0
  rw [show (Sym.var 28).eval (atF5.envAt k g st.data) = src 1 from rfl, hwn] at v1
  rw [show (Sym.var 29).eval (atF5.envAt k g st.data) = src 2 from rfl, hwn] at v2
  rw [show (Sym.bin .add .W64 (.var 23) (.bin .mul .W64 (.bin .mul .W64 (.var 20) (.var 24)) (.lit 8))).eval (atF5.envAt k g st.data) = off sb (8 * (l * N)) from lane_addr sb l N] at v3
  rw [show (Sym.var 25).eval (atF5.envAt k g st.data) = BitVec.ofNat 64 (N / 8) from rfl, nat64 (by omega)] at v4
  exact lane_mk hN hsrc v0 v1 v2 v3 v4

/-- **The loop**, two lanes a turn: lane `i` is next, `u` turns are left. -/
theorem lanes_loop (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (hv : (v, 40 * n) ∈ own) (hv1 : (v, 40 * n) ∉ own1)
    (hw : (wb, cw) ∈ own1) (hcw : 24 * n ≤ cw) (hwt : ∀ l < n, EAt d1 (off wb (24 * l)) (wt l)) (hN : N < 2 ^ 64) (hn : n < 65) (cont : ∀ st', Mid' st'.data → LanesDone v sb n N wt k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u i : Nat), i + 2 * u = 2 * (n / 2) → 0 < u → ∀ {st : MachineState}, Mid' st.data → st.pc = Host.addrOf (k + 1861) → Reaches s0 st →
      (reg st.data .rbx = off wb (24 * i) ∧ reg st.data .r8 = off v (40 * i + 72) ∧ reg st.data .rsi = BitVec.ofNat 64 i ∧ reg st.data .r11 = off sb (8 * (i * N))) →
      (reg st.data .rdi = BitVec.ofNat 64 (2 * (n / 2)) ∧ reg st.data .r9 = BitVec.ofNat 64 (8 * (2 * N)) ∧ reg st.data .r10 = BitVec.ofNat 64 (8 * N) ∧ reg st.data .rdx = BitVec.ofNat 64 (N / 8) ∧ reg st.data .rax = BitVec.ofNat 64 n) →
      (reg st.data .r15 = wb ∧ reg st.data .rcx = v ∧ reg st.data .r12 = sb ∧ reg st.data .rbp = BitVec.ofNat 64 N) → (∀ l < i, LaneAt st.data.dmem v sb N (wt l) l) → Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  intro u
  induction u with
  | zero => intro i _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
  intro i hiu _ st hM hpc hr ⟨rbx, r8, rsi, r11⟩ ⟨rdi, r9, r10, rdx, rax⟩ ⟨r15, rcx, r12, rbp⟩ hL
  have hin2 : i + 2 ≤ n := by omega
  have hk := hM.kept
  have hwo := hM.sub _ hw
  have hne : (wb, cw) ≠ (v, 40 * n) := fun h ↦ hv1 (h ▸ hw)
  have hE1 := extra_one H hk hwo (o := 24 * i) (n := 48) (by decide) (by show _ ≤ cw; omega)
  have hE2 := extra_one H hk hv (o := 40 * i) (n := 80) (by decide) (by show _ ≤ 40 * n; omega)
  have hE := hE1.cons hE2 fun r' hr' ↦ by
    obtain rfl := List.mem_singleton.mp hr'
    exact parts_apart H hk hwo hv hne (n := 48) (n' := 80) (by decide) (by decide) (by show _ ≤ cw; omega) (by show _ ≤ 40 * n; omega)
  have hsrc : ∀ l < n, EAt st.data.dmem (off wb (24 * l)) (wt l) := fun l hl ↦ ((Eqs.ofOwn hM.same (.inr ⟨_, hw, rfl, hcw⟩)).sub (o := 24 * l) (k := 24) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) (hwt l hl)
  let src : Nat → BitVec 64 := fun j ↦ BitVec.ofNat 64 (wordOf st.data.dmem (off (off wb (24 * i)) (8 * j)) 8)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [off wb (24 * i), off v (40 * i), BitVec.ofNat 64 i, BitVec.ofNat 64 (2 * (n / 2)), off sb (8 * (i * N)), BitVec.ofNat 64 (8 * (2 * N)), BitVec.ofNat 64 (8 * N), BitVec.ofNat 64 (N / 8), BitVec.ofNat 64 n,
    src 0, src 1, src 2, src 3, src 4, src 5]
  have hA : WideAt m0 recFrame [(off wb (24 * i), 48), (off v (40 * i), 80)] atF4 g := rfl
  have b1 : (atF4.envAt k g st.data).base 1 = off wb (24 * i) := wide_base' (i := 0) hA rfl
  have b2 : (atF4.envAt k g st.data).base 2 = off v (40 * i) := wide_base' (i := 1) hA rfl
  have hmp := (hE1.map _ List.mem_cons_self).1
  have hin : ∀ q, InRange (off v (40 * i)) 80 q → InRange v (40 * n) q := (part H hk hv (o := 40 * i) (n := 80) (by show _ ≤ 40 * n; omega)).2.2.1
  have hwn : ∀ o, (BitVec.ofNat 64 (wordOf st.data.dmem (off (off wb (24 * i)) o) 8)).toNat = wordOf st.data.dmem (off (off wb (24 * i)) o) 8 := fun o ↦ nat64 (wordOf_lt _ _)
  have eadd : BinOp.apply .add .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 i) = BitVec.ofNat 64 (i + 2) := by rw [add_nat64, Nat.add_comm]
  -- What the three leaves share.
  have fin : ∀ (S1 : SState) (c : List (SBool × Bool)) (b : Nat), writesWithin S1 [(2, 0, 80)] = true → S1.reg .rsp = some (.ptr 0 (8 : Nat)) →
      (∀ q ∈ [(0, .var 27), (8, .var 28), (16, .var 29), (24, .var 22), (32, .var 25), (40, .var 30), (48, .var 31), (56, .var 32), (64, .bin .add .W64 (.var 22) (.var 24)), (72, .var 25)], hasWord atF4 S1 2 q.1 q.2 = true) →
      ∀ s1, (Leaf.mk c S1 (.at b)).Holds (atF4.envAt k g st.data) k s1 → Mid' s1.data ∧ ∀ l < i + 2, LaneAt s1.data.dmem v sb N (wt l) l := by
    intro S1 c b hww hsp hwd s1 hl
    obtain ⟨M1, -, -, -⟩ := seg_leaf H hAr hS hk hA hE hM.sub hl (f' := recFrame) (o := 8) (lim := [(2, 0, 80)]) hsp (by omega) hww fun p hp' ↦ by
      obtain rfl := List.mem_singleton.mp hp'
      exact .inr ⟨1, _, rfl, rfl, Nat.le_refl _, _, hv, hv1, hin⟩
    obtain ⟨-, -, hx⟩ := wide_leaf H hAr hk (by decide) hS hA hE hl (f' := recFrame) (o := 8) (lim := [(2, 0, 80)]) hsp (by omega) hww fun p hp' ↦ by
      obtain rfl := List.mem_singleton.mp hp'
      exact .inr ⟨1, _, rfl, rfl, Nat.le_refl _, fun q hq ↦ .inr ⟨_, hv, hin q hq⟩⟩
    have hx' : ∀ q, ¬ scratchRet m0 S q → ¬ ((off v (40 * i)).toNat + 0 ≤ q.toNat ∧ q.toNat < (off v (40 * i)).toNat + 80) → s1.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ hx q h1 fun p hp' j r e1 e2 ↦ by
      obtain rfl := List.mem_singleton.mp hp'
      obtain rfl : j = 1 := by simp only at e1; omega
      cases e2
      exact h2
    have wd : ∀ {o : Nat} {y : Sym}, (o, y) ∈ [(0, .var 27), (8, .var 28), (16, .var 29), (24, .var 22), (32, .var 25), (40, .var 30), (48, .var 31), (56, .var 32), (64, .bin .add .W64 (.var 22) (.var 24)), (72, .var 25)] →
        WordAt s1.data.dmem (off v (40 * i) + BitVec.ofNat 64 o) 8 (y.eval (atF4.envAt k g st.data)).toNat := fun h ↦ wide_word (r := (off v (40 * i), 80)) hA hl (i := 1) (hwd _ h) rfl
    have M := hM.trans_keep M1
    rw [show frOf [(2, 0, 80)] = [] from rfl, List.append_nil] at M
    refine ⟨M, fun l hl' ↦ ?_⟩
    by_cases hli : l < i
    · exact lanes_out H hk hv (by omega) hx' hli (by decide) (hL l hli)
    have v0 := wd (o := 0) (y := .var 27) (by simp)
    have v1 := wd (o := 8) (y := .var 28) (by simp)
    have v2 := wd (o := 16) (y := .var 29) (by simp)
    have v3 := wd (o := 24) (y := .var 22) (by simp)
    have v4 := wd (o := 32) (y := .var 25) (by simp)
    have v5 := wd (o := 40) (y := .var 30) (by simp)
    have v6 := wd (o := 48) (y := .var 31) (by simp)
    have v7 := wd (o := 56) (y := .var 32) (by simp)
    have v8 := wd (o := 64) (y := .bin .add .W64 (.var 22) (.var 24)) (by simp)
    have v9 := wd (o := 72) (y := .var 25) (by simp)
    rw [show (Sym.var 27).eval (atF4.envAt k g st.data) = src 0 from rfl, hwn] at v0
    rw [show (Sym.var 28).eval (atF4.envAt k g st.data) = src 1 from rfl, hwn] at v1
    rw [show (Sym.var 29).eval (atF4.envAt k g st.data) = src 2 from rfl, hwn] at v2
    rw [show (Sym.var 22).eval (atF4.envAt k g st.data) = off sb (8 * (i * N)) from rfl] at v3
    rw [show (Sym.var 25).eval (atF4.envAt k g st.data) = BitVec.ofNat 64 (N / 8) from rfl, nat64 (by omega)] at v4 v9
    rw [show (Sym.var 30).eval (atF4.envAt k g st.data) = src 3 from rfl, hwn] at v5
    rw [show (Sym.var 31).eval (atF4.envAt k g st.data) = src 4 from rfl, hwn] at v6
    rw [show (Sym.var 32).eval (atF4.envAt k g st.data) = src 5 from rfl, hwn] at v7
    rw [show (Sym.bin .add .W64 (.var 22) (.var 24)).eval (atF4.envAt k g st.data) = off sb (8 * ((i + 1) * N)) from (off_add sb _ _).trans (congrArg (off sb) (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]))] at v8
    have hc : l = i ∨ l = i + 1 := by omega
    rcases hc with rfl | rfl
    · exact lane_mk hN (hsrc l (by omega)) v0 v1 v2 v3 v4
    · have ev : ∀ o, off (off v (40 * (i + 1))) o = off (off v (40 * i)) (40 + o) := fun o ↦ by rw [off_off, off_off]; congr 1; omega
      have es : ∀ o, off (off wb (24 * (i + 1))) o = off (off wb (24 * i)) (24 + o) := fun o ↦ by rw [off_off, off_off]; congr 1; omega
      refine lane_mk hN (hsrc (i + 1) (by omega)) ?_ ?_ ?_ ?_ ?_
      · rw [ev, es]; exact v5
      · rw [ev, es]; exact v6
      · rw [ev, es]; exact v7
      · rw [ev]; exact v8
      · rw [ev]; exact v9
  have hcmp : ∀ {b : Bool}, (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (2 * (n / 2))) (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (BitVec.ofNat 64 i))) = b → (b = true ↔ 0 < u) := fun {b} h ↦ by
    rw [eadd, eq_nat64 (by omega) (by omega)] at h
    rw [← h, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have hodd : ∀ {b : Bool}, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b → (b = true ↔ n % 2 = 0) := fun h ↦ by
    rw [odd_eval n hn] at h
    rw [← h, decide_eq_true_eq]
  refine seg_walk H hS hp hk wF4 hA hE hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun s1 hl r1 ↦ ?_, fun s1 hl r1 ↦ ?_, fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atF4, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · refine .inr (.inr (rbx.trans ?_))
      show _ = (atF4.envAt k g st.data).base 1 + BitVec.ofInt 64 0
      rw [b1, ofInt0]
    · refine .inr (.inr (r8.trans ?_))
      show _ = (atF4.envAt k g st.data).base 2 + BitVec.ofNat 64 72
      rw [b2]
      exact (off_off v (40 * i) 72).symm
    · exact .inr (.inr rsi)
    · exact .inr (.inr rdi)
    · exact .inr (.inr r11)
    · exact .inr (.inr r9)
    · exact .inr (.inr r10)
    · exact .inr (.inr rdx)
    · exact .inr (.inr rax)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
    have hj := List.mem_range.mp hj
    refine ⟨rfl, .inr ⟨0, _, rfl, rfl, ?_⟩⟩
    have h1 : WordAt st.data.dmem (off (off wb (24 * i)) (8 * j)) 8 (src j).toNat := word_self fun t ht ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hmp (8 * j + t) (by show _ < 48; omega)
    have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h1
  · have hu := (hcmp hl.2.1.1).mp rfl
    obtain ⟨M, hL'⟩ := fin _ _ _ (by decide +kernel) rfl (by decide +kernel) s1 hl
    have rg : ∀ r {y : Sym}, wF4.S0.reg r = some y → reg s1.data r = y.eval (atF4.envAt k g st.data) := fun r _ h ↦ hl.1.regs r _ h
    refine ih (i + 2) (by omega) hu M hl.2.2 r1 ⟨(rg .rbx rfl).trans ?_, (rg .r8 rfl).trans ?_, (rg .rsi rfl).trans eadd, (rg .r11 rfl).trans ?_⟩ ⟨rg .rdi rfl, rg .r9 rfl, rg .r10 rfl, rg .rdx rfl, rg .rax rfl⟩
      ⟨(rg .r15 rfl).trans r15, (rg .rcx rfl).trans rcx, (rg .r12 rfl).trans r12, (rg .rbp rfl).trans rbp⟩ hL'
    · show (atF4.envAt k g st.data).base 1 + BitVec.ofNat 64 48 = _
      rw [b1]
      exact (off_off wb _ 48).trans (congrArg (off wb) (by omega))
    · show (atF4.envAt k g st.data).base 2 + BitVec.ofNat 64 152 = _
      rw [b2]
      exact (off_off v _ 152).trans (congrArg (off v) (by omega))
    · refine (?_ : _ = BinOp.apply .add .W64 (off sb (8 * (i * N))) (BitVec.ofNat 64 (8 * (2 * N)))).trans ((off_add sb _ _).trans (congrArg (off sb) (by rw [Nat.add_mul, Nat.mul_add])))
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (8 * (2 * N))) (off sb (8 * (i * N))) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
  · -- All lanes are there.
    have hu : ¬ 0 < u := fun h ↦ absurd ((hcmp hl.2.1.2.1).mpr h) (by decide)
    have he := (hodd hl.2.1.1).mp rfl
    obtain ⟨M, hL'⟩ := fin _ _ _ (by decide +kernel) rfl (by decide +kernel) s1 hl
    have rg : ∀ r {y : Sym}, wF4.S1.reg r = some y → reg s1.data r = y.eval (atF4.envAt k g st.data) := fun r _ h ↦ hl.1.regs r _ h
    exact cont s1 M ⟨hl.2.2, rg .rax rfl, (rg .rcx rfl).trans rcx, (rg .rbp rfl).trans rbp, fun l h ↦ hL' l (by omega)⟩ r1
  · -- One lane is left.
    have hu : ¬ 0 < u := fun h ↦ absurd ((hcmp hl.2.1.2.1).mpr h) (by decide)
    have he : n % 2 ≠ 0 := fun h ↦ absurd ((hodd hl.2.1.1).mpr h) (by decide)
    obtain ⟨M, hL'⟩ := fin _ _ _ (by decide +kernel) rfl (by decide +kernel) s1 hl
    have rg : ∀ r {y : Sym}, wF4.S1.reg r = some y → reg s1.data r = y.eval (atF4.envAt k g st.data) := fun r _ h ↦ hl.1.regs r _ h
    exact lane_last H hAr hS hp hv hv1 hw hcw hwt (i := i + 2) (by omega) M hl.2.2 r1 ((rg .rsi rfl).trans eadd) ((rg .r15 rfl).trans r15) ((rg .rcx rfl).trans rcx) ((rg .r12 rfl).trans r12) ((rg .rbp rfl).trans rbp) (rg .rdx rfl) (rg .rax rfl) hN hL' cont

end

#guard_axioms lane_last
#guard_axioms lanes_loop

end

end ProverAsm.Whir.Rec.Zero
