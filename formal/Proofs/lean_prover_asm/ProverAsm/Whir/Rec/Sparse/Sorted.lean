module

public import ProverAsm.Whir.Rec.Sparse.Pairs
public import ProverX64V3Clmul.Whir.Sorts.Contract
import all ProverAsm.Whir.Rec.Sparse.Walks1
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Bus.X64.Sort.Kit
import ProverAsm.Heavy

/-!
# The sparse arm: the nonzeros are sorted (x86-64)

`pairs_sorted`: from 4863 to 4870. Of 21 or more pairs the code makes a `Vec` at `608(%rsp)` and calls `ipnsort`. The inline insertion sort of fewer pairs has no run: no level has so few queries.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Contract.Sort
open ProverAsm.Commit.X64.Keep (ult_nat eq_nat)
open ProverAsm.Whir.Rec.OpenFirst (part_ok)
open ProverX64V3Clmul.Whir.Open (Has)
open ProverX64V3Clmul.Whir.Open.HeapWalk (shift_add)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The positions of nonzeros. -/
def posW (nz : List (Nat × E)) (i : Nat) : Nat := (nz.getD i (0, 0)).1

/-- The words of their values. -/
def valW (nz : List (Nat × E)) (q : Nat) : Nat := eWord (nz.getD (q / 3) (0, 0)).2 (q % 3)

/-- The `Vec` of the nonzeros. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 616, 640)]

end

public section

/-- **The pairs as a list** from their words. -/
theorem elems_of_has {nz : List (Nat × E)} {p : BitVec 64} {m : MachineData} (h : ∀ i < 4 * nz.length, WordAt m.dmem (p + BitVec.ofNat 64 (8 * i)) 8 (pairW (posW nz) (valW nz) i)) : ElemsAt UsizeEAt 32 m.dmem p nz := fun i hi ↦ by
  have e0 : nz.getD i (0, 0) = nz[i] := List.getD_eq_getElem _ _ hi
  have w0 := h (4 * i) (by omega)
  rw [pairW_pos _ _ rfl, show 8 * (4 * i) = 32 * i by omega] at w0
  have wv : ∀ t < 3, WordAt m.dmem (off (off p (32 * i)) 8 + BitVec.ofNat 64 (8 * t)) 8 (eWord nz[i].2 t) := fun t ht ↦ by
    have := h (4 * i + (t + 1)) (by omega)
    rw [pairW_val (posW nz) (valW nz) rfl ht, valW, show (3 * i + t) / 3 = i by omega, show (3 * i + t) % 3 = t by omega, e0] at this
    have e : off (off p (32 * i)) 8 + BitVec.ofNat 64 (8 * t) = p + BitVec.ofNat 64 (8 * (4 * i + (t + 1))) := by
      unfold off
      rw [shift_add, shift_add]
      congr 2
      omega
    rw [e]
    exact this
  have e1 : posW nz i = nz[i].1 := congrArg Prod.fst e0
  rw [e1] at w0
  have w1 := wv 0 (by decide)
  rw [show off (off p (32 * i)) 8 + BitVec.ofNat 64 (8 * 0) = off (off p (32 * i)) 8 from BitVec.add_zero _] at w1
  exact ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt w0 (w0.2 ▸ wordOf_lt_pow _ _ 8), eAt_bytes ⟨w1, wv 1 (by decide), wv 2 (by decide)⟩⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 own2 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}
  {p : BitVec 64} {n : Nat}

/-- **A call of `ipnsort`** on a held block of pairs. -/
theorem Cx.sort (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeESpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (h12 : ∀ b ∈ own1, b ∈ own2) (h2 : ∀ b ∈ own2, b ∈ own) (hp : (p, 32 * n) ∈ own) (hp2 : (p, 32 * n) ∉ own2)
    {nz : List (Nat × E)} (hl : nz.length = n) (hn : 21 ≤ n) (hn' : n < 2 ^ 20) (hnz : ElemsAt UsizeEAt 32 st.data.dmem p nz) (hdi : reg st.data .rdi = p) (hsi : (reg st.data .rsi).toNat = n)
    (hpc : st.pc = Kraken.label! ipnsortUsizeELabel) (hr : Reaches s0 st)
    (cont : ∀ st' σ'' ys, Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines own L st'.data → StepKept m0 own2 st.data st'.data → ElemsAt UsizeEAt 32 st'.data.dmem p ys → ys.Perm nz → ys.Pairwise (fun x y ↦ x.1 ≤ y.1) →
      st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  have H := C.home
  have hfr : recFrame = 7816 := rfl
  have hlv := hk.la.2.2 _ (hk.own.live _ hp)
  have hw : p.toNat + 32 * n ≤ 2 ^ 64 := hlv.2.1
  have hlt : p.toNat + 32 * n < 2 ^ 64 := hlv.2.2.2.2.2
  have hmine : ∀ q, InRange p (32 * n) q → Mine S ps own m0 q := fun q hq ↦ .inr (.inr ⟨_, hp, hq⟩)
  have hL : Lent S Sr ps own m0 st.data [(p, 32 * n)] := fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨hw, fun q hq ↦ ⟨hmine q hq, fun hs ↦ hk.own_stk H hp hq (stk_ret H (hk.callee_ret H (by omega) hSr hs))⟩⟩
  have hrg : Regions σ' st.data Sr [(p, 32 * n)] := hL.regions H hk (by omega) (by omega) hSr (fun r hr h0 ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact absurd (show 32 * n = 0 from h0) (by omega)) (List.pairwise_singleton _ _)
  have hru := hk.rule H (by decide) (by omega)
  have hoff : ∀ x ∈ own, x ≠ (p, 32 * n) → ∀ q, InRange x.1 x.2 q → ¬ InRange p (32 * n) q := fun x hx hxc q h3 h4 ↦ hxc (live_eq hk.la (hk.own.live _ hx) (hk.own.live _ hp) h3 h4)
  refine lib_step (hsort σ' nz) hpc ?_ hr fun s1 hpc1 hsp1 hq _ hr1 ↦ ?_
  · unfold SortPre
    rw [hdi, hl]
    exact ⟨hk.rtPre H (by omega) hSr, hnz, hsi, hn, hlt, by omega, hrg, hru.2, hru.1⟩
  obtain ⟨σ2, ys, hpost, hlive, hno, hys, hperm, hsrt, hdf⟩ := hq
  rw [hdi, hl] at hpost hno
  rw [hdi] at hys
  have hG : ∀ o < recFrame + 8 + 8, InRange p (32 * n) (slot m0 recFrame o) → ∃ r ∈ ([] : List (Nat × Nat)), r.1 ≤ o ∧ o < r.2 := fun o ho hw ↦ by
    have hs := slot_cases H C.args (F := recFrame) (by omega) ho
    exact ((hk.own_src hp hw).elim hs.1.1 fun ⟨r, hr, hi⟩ ↦ hs.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hi⟩).elim
  have hf := frSame_rt H C.args hk hSr hpost hG
  have ho2 : OwnSame own2 st.data.dmem s1.data.dmem := ownSame_rt H hk (by omega) hSr hpost h2 fun b hb q hq hw ↦ hoff b (h2 b hb) (fun he ↦ hp2 (he ▸ hb)) q hq hw
  have hps := ps_same_rt H hk (F := recFrame) (by decide) hSr hpost fun q hq hw ↦ hk.own_ps H hp hw hq
  have hkk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines own s1.data :=
    hk.rtCall (old := []) (new := []) H (by omega) hSr hpost (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk.rsp hsp1) hdf (fun b ↦ by rw [hlive]; simp) (fun _ hb ↦ absurd hb List.not_mem_nil) hmine (fun q h1 h2 ↦ absurd h2 (hno q h1)) (fun _ h ↦ h.elim)
      (fun _ hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup hk.own hk.la)
  have hff := hM.frame.trans hf
  rw [List.append_nil] at hff
  exact cont s1 σ2 ys ⟨⟨hkk, hff, hM.same.trans (ho2.sub h12), hM.sub⟩, fun q hq ↦ (hps _ List.mem_cons_self q hq).trans (hM.state q hq)⟩ ⟨hf, ho2⟩ hys hperm hsrt hpc1 hpost.1.1 hr1

/-- **The nonzeros are sorted**: from 4863 to 4870. -/
theorem pairs_sorted (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeESpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data) (h12 : ∀ b ∈ own1, b ∈ own2) (h2 : ∀ b ∈ own2, b ∈ own) (hp : (p, 32 * n) ∈ own) (hp2 : (p, 32 * n) ∉ own2)
    {nz : List (Nat × E)} (hl : nz.length = n) (hn : 21 ≤ n) (hn' : n < 2 ^ 20) (hnz : Has (4 * n) (pairW (posW nz) (valW nz)) p st.data) (rax : reg st.data .rax = p) (r15 : reg st.data .r15 = BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 4863)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'' ys, Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines own (L ++ frOf limF) st'.data → FrSame m0 recFrame frN (frOf limF) st.data.dmem st'.data.dmem → OwnSame own2 st.data.dmem st'.data.dmem →
      Ws m0 [(608, n), (616, p.toNat), (624, n)] st'.data → ElemsAt UsizeEAt 32 st'.data.dmem p ys → ys.Perm nz → ys.Pairwise (fun x y ↦ x.1 ≤ y.1) → reg st'.data .r13 = 1 →
      st'.pc = Host.addrOf (k + 4870) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have t1 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = false := (eq_nat (by omega) (by decide)).trans (decide_eq_false (by omega))
  have t21 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 21) = false := (ult_nat (by omega) (by decide)).trans (decide_eq_false (by omega))
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [p, BitVec.ofNat 64 n]
  refine C.go hM hpc hr vF (A := aF) (g := g) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr rax), .inr (.inr r15), trivial⟩ trivial ⟨rfl, trivial, trivial, trivial⟩ ⟨fun s1 h1 hr1 ↦ ?_, fun s1 h1 _ ↦ ?_, fun s1 h1 _ ↦ ?_, trivial⟩
  swap
  · have h : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 21)) = false := h1.2.1.1
    rw [t21] at h
    exact absurd h (by decide)
  swap
  · have h : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) = false := h1.2.1.1
    rw [t1] at h
    exact absurd h (by decide)
  obtain ⟨hM1, f1, o1, fw, rg, -⟩ := C.end0 hM h1 noExtra rfl (recFrame + 8) 0 rfl (by omega) limF (by decide +kernel) (by decide)
  have W1 : Ws m0 [(608, n), (616, p.toNat), (624, n)] s1.data := by
    have a1 := fw (o := 608) (v := .var 19) (by decide +kernel)
    have a2 := fw (o := 616) (v := .var 18) (by decide +kernel)
    have a3 := fw (o := 624) (v := .var 19) (by decide +kernel)
    have e : (Sym.eval (aF.envAt k g st.data) (.var 19)).toNat = n := nat64 (by omega)
    rw [e] at a1 a3
    exact .cons a1 (.cons a2 (.cons a3 .nil))
  have hb : 8 * (4 * n) ≤ (p, 32 * n).2 := by show 8 * (4 * n) ≤ 32 * n; omega
  have hnz1 : Has (4 * n) (pairW (posW nz) (valW nz)) p s1.data := has_keep (b := (p, 32 * n)) hnz o1 hp hb
  refine C.sort hsort hSr hM1 h12 h2 hp hp2 hl hn hn' (elems_of_has fun i hi ↦ ⟨(part_ok hM1.kept hp (o := 8 * i) (n := 8) (by show _ ≤ 32 * n; omega) (by decide)).1, hnz1 i (by omega)⟩) (rg .rdi rfl)
    ((congrArg BitVec.toNat (rg .rsi rfl)).trans (nat64 (by omega))) h1.2.2.1 hr1 fun s2 σ2 ys hM2 sk2 hys hperm hsrt hpc2 _ hr2 ↦ ?_
  refine C.go hM2 (hpc2.trans h1.2.2.2) hr2 vG (A := aG) (g := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []) (es := []) rfl noExtra ⟨.inl rfl, trivial⟩ trivial ⟨trivial, trivial⟩ ⟨fun s3 h3 hr3 ↦ ?_, trivial⟩
  obtain ⟨hM3, f3, o3, -, rg3, -⟩ := C.end0 hM2 h3 noExtra rfl recFrame 8 rfl (by omega) [] (by decide +kernel) rfl
  rw [show frOf [] = [] from rfl, List.append_nil] at hM3
  have hf := (f1.trans sk2.1).trans f3
  rw [show frOf [] = [] from rfl, List.append_nil, List.append_nil] at hf
  refine cont s3 σ2 ys hM3 hf (((o1.sub h2).trans sk2.2).trans (o3.sub h2)) ((W1.keep sk2.1 rfl).keep f3 rfl) ?_ hperm hsrt (rg3 .r13 rfl) h3.2.2 hr3
  exact ProverAsm.Bus.X64.Sort.ElemsAt.of_eq ProverAsm.Bus.X64.Sort.usizeEAt_local hys fun i hi ↦ Eqs.ofOwn o3 (.inr ⟨_, hp, rfl, by show 32 * ys.length ≤ 32 * n; rw [hperm.length_eq, hl]⟩) i hi

end

#guard_axioms Cx.sort
#guard_axioms pairs_sorted

end

end ProverAsm.Whir.Rec.Sparse
