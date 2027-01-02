module

public import ProverAsm.Bus.X64.Products.Build.Store
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A tree's levels: the last level (603 to 1196)

- `Built`: all levels that the walk reads are made.
- `Pair`: an odd depth's level under the root has two scalars, and the block for the root is there (1132). `RootRow`: their product, as a step from there to 1183.
- `to_built`: from the loop's end to `Built`, given that step.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

section
variable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData)

/-- **The levels are made**: the even ones and the last (1196). -/
structure Built (k : Nat) (B : Bufs) (u : Fin 3) (P : BitVec 64) (h0 : MachineData) (lines : Nat → BitVec 64 × Nat) (lv : Nat → Buf) (xs : Nat → List E) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1196)
  hold : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrC (restO B g u) h0.dmem lines (depth m0) (lvOwn g.D P lv ++ restO B g u) σ' st.data
  lev : Lev g.D st.data.dmem P lv xs
  has : Has g u (fun j ↦ j % 2 = 0 ∨ j = g.D) lv xs
  r15 : reg st.data .r15 = BitVec.ofNat 64 (2 ^ 59)

/-- The root `x` is in its block at `q` (1183). -/
structure Rooted (k : Nat) (B : Bufs) (u : Fin 3) (P : BitVec 64) (h0 : MachineData) (lines : Nat → BitVec 64 × Nat) (lv : Nat → Buf) (xs : Nat → List E) (q : BitVec 64) (x : E) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1183)
  hold : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrC (restO B g u) h0.dmem lines (depth m0) ((q, 24) :: (lvOwn g.D P lv ++ restO B g u)) σ' st.data
  lev : Lev g.D st.data.dmem P lv xs
  root : EsAt st.data.dmem q [x]
  rbx : reg st.data .rbx = q
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 59)

/-- The two scalars `x` and `y` under the root are in the frame and in registers, and the block for the root is at RAX (1132). -/
structure Pair (k : Nat) (B : Bufs) (u : Fin 3) (P : BitVec 64) (h0 : MachineData) (lines : Nat → BitVec 64 × Nat) (lv : Nat → Buf) (xs : Nat → List E) (q : BitVec 64) (x y : E) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1132)
  hold : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrC (restO B g u) h0.dmem lines (depth m0) ((q, 24) :: (lvOwn g.D P lv ++ restO B g u)) σ' st.data
  lev : Lev g.D st.data.dmem P lv xs
  rax : reg st.data .rax = q
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 59)
  x2 : reg st.data .r15 = lwk 2 x
  y2 : reg st.data .r14 = lwk 2 y
  x0 : FW m0 st.data 224 (lwk 0 x).toNat
  x1 : FW m0 st.data 232 (lwk 1 x).toNat
  y0 : FW m0 st.data 160 (lwk 0 y).toNat
  y1 : FW m0 st.data 168 (lwk 1 y).toNat

/-- **The root's product** (1132 to 1183). -/
def RootRow (k : Nat) : Prop :=
  ∀ {B : Bufs} {u : Fin 3} {P : BitVec 64} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {lv : Nat → Buf} {xs : Nat → List E} {q : BitVec 64} {x y : E} {σ' : RtState} {s0 st : MachineState} {R : MachineState → Prop},
    Pair rt S σ T pool wp tb cell sc g m0 k B u P h0 lines lv xs q x y σ' st → Reaches s0 st →
      (∀ st', Rooted rt S σ T pool wp tb cell sc g m0 k B u P h0 lines lv xs q (x * y) σ' st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st

end

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {B : Bufs} {R : MachineState → Prop} {u : Fin 3} {P q : BitVec 64} {i : Nat} {lv : Nat → Buf} {xs : Nat → List E} {x : E}

local notation "Cx'" => Cx rt S Sr σ T pool wp tb cell sc g m0 k
local notation "Top'" => Top rt S σ T pool wp tb cell sc g m0 k
local notation "Built'" => Built rt S σ T pool wp tb cell sc g m0 k
local notation "Rooted'" => Rooted rt S σ T pool wp tb cell sc g m0 k

set_option maxHeartbeats 1000000 in
/-- **The root's level comes into the `Vec`** (1183 to 1196). -/
theorem rooted_built (X : Cx') (F : Rooted' B u P h0 lines lv xs q x σ' st) (hodd : g.D % 2 = 1) (hq8 : q.toNat % 8 = 0) (hh : Has g u (fun j ↦ j % 2 = 0) lv xs) (hx : StoresLevel [x] ((layersOf g u).getD g.D #[])) (b464 : FW m0 h0 464 P.toNat) (b576 : FW m0 h0 576 (3 * g.D))
    (hs : Reaches s0 st) (cont : ∀ st' lv' xs', Built' B u P h0 lines lv' xs' σ' st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := X.home
  have hD := X.call.small
  have Q := F.hold
  have hnd := own_nodup Q.kept
  obtain ⟨e0, e0'⟩ := (hh g.D le_rfl).2 (by omega)
  have hpb : (P, 24 * (g.D + 1)) ∈ (q, 24) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)
  have hqb : (q, 24) ∈ (q, 24) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_self
  have lq := own_live Q.kept hqb
  have lp := own_live Q.kept hpb
  simp only at lq lp
  have hnd1 := (List.nodup_cons.mp hnd).2
  have hnot : (P, 24 * (g.D + 1)) ∉ restO B g u := fun h ↦ (List.nodup_cons.mp hnd1).1 (List.mem_append_right _ h)
  have hqp : (q, 24) ≠ (P, 24 * (g.D + 1)) := fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ List.mem_append_left _ List.mem_cons_self)
  have hrs : (rooted g.D).regions (ghosts m0 [P, 0, q]) = frameReg m0 :: [(P, 24 * (g.D + 1))] := rfl
  refine Q.walk H X.placed (rooted_ok g.D (by omega) hodd) (fs := [(576, .lit (3 * g.D)), (464, .ptr 1 0)]) (ms := [⟨1, 24 * g.D, 8, .lit 0⟩]) (c := (P, 24 * (g.D + 1))) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H Q.kept hpb) (List.pairwise_singleton _ _) F.pc ⟨F.rbx, F.r12, trivial⟩ ⟨at_num (Q.frame.word rfl (Nat.le_of_ble_eq_true rfl) b576), at_ptr (i := 0) hrs rfl (Q.frame.word rfl (by decide) b464), trivial⟩
    (fun w hw ↦ by
      rw [List.mem_singleton.mp hw]
      refine at_word (i := 0) hrs rfl ?_ rfl
      have := (F.lev.hdr g.D le_rfl).cap
      rw [e0] at this
      exact .ofNat (wordAt_of_usizeAt this)) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨hpb, hnot⟩)
    (fun w hw p hp b n hb x hx ↦ by rw [List.mem_singleton.mp hw] at hp; rw [List.mem_singleton.mp hp, hrs] at hb; cases hb; exact hx) hs ⟨fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
  obtain ⟨Q1, sm⟩ := hlv1 rfl
  obtain ⟨-, -, q1, r1, -, z1⟩ := G1.live rfl
  have hv : Src st1.data.dmem ⟨q, 1⟩ [x] := ⟨le_rfl, (by decide : 1 < 2 ^ 63), lq.2.2.1, hq8, Ag.es F.root fun j hj ↦ by
    have hin : InRange q 24 (q + BitVec.ofNat 64 j) := inRange_lt' hj
    exact sm _ (Q.kept.own_stk H hqb hin) fun _ hx ↦ hqp (own_eq Q.kept hqb hpb hin hx)⟩
  have hdr : (Buf.mk q 1).At st1.data.dmem (off P (24 * g.D)) [x].length := by
    have h1 : Runtime.WordAt st1.data.dmem (P + BitVec.ofNat 64 (24 * g.D)) 8 (BitVec.ofNat 64 1).toNat := mem_of_allOf z1 (a := (1, 24 * g.D, .lit 1)) (.head _) _ (24 * (g.D + 1)) (by rw [hrs]; rfl)
    have h2 : Runtime.WordAt st1.data.dmem (P + BitVec.ofNat 64 (24 * g.D + 8)) 8 q.toNat := mem_of_allOf z1 (a := (1, 24 * g.D + 8, .var 20)) (.tail _ (.head _)) _ (24 * (g.D + 1)) (by rw [hrs]; rfl)
    have h3 : Runtime.WordAt st1.data.dmem (P + BitVec.ofNat 64 (24 * g.D + 16)) 8 (BitVec.ofNat 64 1).toNat := mem_of_allOf z1 (a := (1, 24 * g.D + 16, .lit 1)) (.tail _ (.tail _ (.head _))) _ (24 * (g.D + 1)) (by rw [hrs]; rfl)
    exact hv.at h1 (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h2) (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h3)
  have hl1 : Lev g.D st1.data.dmem P (Function.update lv g.D ⟨q, 1⟩) (Function.update xs g.D [x]) := by
    refine F.lev.change lp.2.2.2.2.2 (J := [g.D]) (fun j hj ↦ by rw [List.mem_singleton.mp hj]) (fun j hj ↦ have hne : j ≠ g.D := fun e ↦ hj (e ▸ List.mem_singleton_self _); ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩)
      (fun j hj ↦ by rw [List.mem_singleton.mp hj, Function.update_self, Function.update_self]; exact ⟨hdr, hv.val⟩) (fun x ⟨b, hb, hx⟩ hj ↦ ?_) (lv_apart Q.kept (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)) (List.nodup_append.mp hnd1).1)
    refine q1 x (Q.kept.own_stk H (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) hx) fun p hp b' n hb' hx' ↦ hj g.D (.head _) ?_
    rw [List.mem_singleton.mp hp, hrs] at hb'
    cases hb'
    rw [List.mem_singleton.mp hp] at hx'
    simp only at hx'
    omega
  refine cont st1 _ _ ⟨G1.stop _ rfl, Q1.perm ?_, hl1, hh.set hx fun j _ ↦ Iff.rfl, r1.1⟩ hs1
  have := (lvOwn_set (P := P) (le_refl g.D) e0 ⟨q, 1⟩).append_right (restO B g u)
  rw [block_one (by show 1 ≠ 0; decide)] at this
  exact this

set_option maxHeartbeats 2000000 in
/-- **The loop's end to the last level.** -/
theorem to_built (X : Cx') (hroot : RootRow rt S σ T pool wp tb cell sc g m0 k) (t : Top' B u P h0 lines i lv xs σ' st) (hi : g.D < i + 2) (b464 : FW m0 h0 464 P.toNat) (b576 : FW m0 h0 576 (3 * g.D)) (hs : Reaches s0 st)
    (stop : ∀ st', ProductsRefused k s0 st' → R st') (cont : ∀ st' σ'' lines' lv' xs', Built' B u P h0 lines' lv' xs' σ'' st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := X.home
  have hD := X.call.small
  have hD0 := X.pos
  have Q := t.hold
  have hpc : st.pc = Host.addrOf (k + 603) := by rw [t.pc, ite_eq_right (by omega)]
  have hle := t.le
  have hev := t.even
  by_cases he : g.D % 2 = 0
  · obtain rfl : i = g.D := by omega
    have hrs : (even g.D).regions (ghosts m0 []) = frameReg m0 :: [] := rfl
    refine Q.walk H X.placed (even_ok g.D (by omega) hD0) (fs := []) (ms := []) (c := (0, 0)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs (fun _ h ↦ by cases h) .nil hpc ⟨t.r14, t.rax, t.r15, trivial⟩ trivial (fun _ h ↦ by cases h) trivial trivial
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp ↦ by rw [List.mem_singleton.mp hw] at hp; cases hp) hs ⟨fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
    obtain ⟨Q1, sm⟩ := hlv1 rfl
    obtain ⟨-, -, -, r1, -, -⟩ := G1.live rfl
    have so := same_of H Q.kept fun q hq ↦ sm q hq fun h ↦ absurd rfl h
    exact cont st1 σ' lines lv xs ⟨G1.stop _ rfl, Q1, t.lev.keep (so.sub fun b hb ↦ List.mem_append_left _ hb), t.has.congr fun j hj ↦ by omega, r1.1⟩ hs1
  · have hi1 : i + 1 = g.D := by omega
    have hh : Has g u (fun j ↦ j % 2 = 0) lv xs := t.has.congr fun j hj ↦ by omega
    have hst := (t.has i hle).1 ⟨hev, le_rfl⟩
    obtain ⟨hn, hr⟩ := layer_root (sixteens_of X u).1 hi1 hst
    have hv := t.lev.hdr i hle
    have hvl := t.lev.val i hle
    have hsy : "malloc" ∈ runtimeSyms := by decide
    have hpb : (P, 24 * (g.D + 1)) ∈ lvOwn g.D P lv ++ restO B g u := List.mem_append_left _ List.mem_cons_self
    have hcb : ((lv i).ptr, 24 * (lv i).cap) ∈ lvBlocks g.D lv := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by rw [block_one (by have := hv.le; omega)]; exact List.mem_cons_self⟩
    have hcb' : ((lv i).ptr, 24 * (lv i).cap) ∈ lvOwn g.D P lv ++ restO B g u := List.mem_append_left _ (List.mem_cons_of_mem _ hcb)
    have hnd := own_nodup Q.kept
    have hne : (P, 24 * (g.D + 1)) ≠ ((lv i).ptr, 24 * (lv i).cap) := fun e ↦ (List.nodup_cons.mp (List.nodup_append.mp hnd).1).1 (e ▸ hcb)
    have hcap := hv.le
    have hr15 := t.r15
    have hr14 := t.r14
    rw [show i = g.D - 1 by omega] at hr14
    generalize hN : (xs i).length = n at *
    let x := (xs i).getD 0 0
    let y := (xs i).getD 1 0
    let vs : List (BitVec 64) := [P, (lv i).ptr, gotAddr "malloc", lwk 0 x, lwk 1 x, lwk 2 x, lwk 0 y, lwk 1 y, lwk 2 y]
    have hrs : (root g.D n).regions (ghosts m0 vs) = frameReg m0 :: [(P, 24 * (g.D + 1)), ((lv i).ptr, 24 * n), (gotAddr "malloc", 8)] := rfl
    have limb : ∀ j < 3 * n, Runtime.WordAt st.data.dmem ((lv i).ptr + BitVec.ofNat 64 (8 * j)) 8 (ghosts m0 vs (21 + j)).toNat := fun j hj ↦ by
      have h1 := esAt_words hvl (e := j / 3) (m := j % 3) (by omega) (Nat.mod_lt _ (by decide))
      rw [show 24 * (j / 3) + 8 * (j % 3) = 8 * j by omega] at h1
      have : j < 6 := by omega
      interval_cases j <;> exact h1
    have part : ∀ x, InRange (lv i).ptr (24 * n) x → InRange (lv i).ptr (24 * (lv i).cap) x := fun x hx ↦ Nat.lt_of_lt_of_le hx (by omega)
    have sc1 : Seen S m0 st.data.dmem ((lv i).ptr, 24 * n) := by
      have := (own_seen H Q.kept hcb').part (o := 0) (k := 24 * n) (by simp only; omega) (by omega)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have a1 := own_apart Q.kept hpb hcb' hne
    have a2 := got_own Q.kept hsy hpb
    have a3 := got_own Q.kept hsy hcb'
    have hdp : off P (24 * (g.D - 1)) = off P (24 * i) := by rw [show g.D - 1 = i by omega]
    refine Q.walk H X.placed (root_ok g.D (by omega) (by omega) n (by omega) (by omega)) (fs := [(464, .ptr 1 0)]) (ms := [⟨1, 24 * (g.D - 1) + 8, 8, .ptr 2 0⟩, ⟨1, 24 * (g.D - 1) + 16, 8, .lit n⟩, ⟨3, 0, 8, .label "malloc"⟩] ++ (List.range (3 * n)).map fun i ↦ ⟨2, 8 * i, 8, .var (21 + i)⟩)
      (c := (0, 0)) (bs := [(160, 16), (224, 16)]) (bd := []) ⟨rfl, rfl, rfl, by decide⟩ hrs (fun r hr ↦ ?_) ?_ hpc ⟨hr14, t.rax, hr15, trivial⟩ ⟨at_ptr (i := 0) hrs rfl (Q.frame.word rfl (by decide) b464), trivial⟩ (fun w hw ↦ ?_)
      ⟨base_at (i := 2) hrs rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl (by rcases hn with rfl | rfl <;> rfl)) (fun w hw p hp ↦ by rcases hn with rfl | rfl <;> (rw [List.mem_singleton.mp hw] at hp; cases hp)) hs ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [own_seen H Q.kept hpb, sc1, got_seen H Q.kept hsy]
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      unfold Apart at a1 a2 a3 ⊢
      simp only at a1 a2 a3 ⊢
      omega
    · rcases List.mem_append.mp hw with hw | hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · refine at_word (i := 0) hrs rfl ?_ (ptr0 (i := 1) hrs rfl)
          have := wordAt_of_usizeAt hv.ptr
          rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show i = g.D - 1 by omega] at this
          rw [show g.D - 1 = i by omega] at this ⊢
          exact .of this rfl
        · refine at_word (i := 0) hrs rfl ?_ rfl
          have := wordAt_of_usizeAt hv.len
          rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
          rw [show g.D - 1 = i by omega]
          exact .ofNat this
        · exact at_word (i := 2) hrs rfl (by rw [BitVec.add_zero]; exact got_label Q.kept hsy) rfl
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        exact at_word (i := 1) hrs rfl (.of (limb j (List.mem_range.mp hj)) rfl) rfl
    have hr0 : StoresLevel [if n = 1 then x else x * y] ((layersOf g u).getD g.D #[]) := hr
    clear_value x y
    -- the block for the root
    have ask : ∀ {j : Nat} {st1 : MachineState}, j ∈ [616, 1130] → (calls.any fun c ↦ c == (j - 1, some "malloc@GOTPCREL")) = true → st1.pc = Kraken.label! "malloc" ∧ retOf st1.data = Host.addrOf (k + j) → (reg st1.data .rdi).toNat = 24 →
        Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrC (restO B g u) h0.dmem lines (depth m0 + 8) (lvOwn g.D P lv ++ restO B g u) σ' st1.data → (∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) → Reaches s0 st1 →
        (∀ st3 σ3 q, st3.pc = Host.addrOf (k + (j + 2)) → Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrC (restO B g u) h0.dmem lines (depth m0) ((q, 24) :: (lvOwn g.D P lv ++ restO B g u)) σ3 st3.data → q.toNat % 8 = 0 →
          reg st3.data .rax = q → (∀ r ∈ [Reg64.r12, .r14, .r15], reg st3.data r = reg st1.data r) → FrSame m0 [] st1.data.dmem st3.data.dmem → OwnSame (lvOwn g.D P lv ++ restO B g u) st.data.dmem st3.data.dmem → Reaches s0 st3 → Eventually (step1 Host.exe) R st3) →
        Eventually (step1 Host.exe) R st1 := by
      intro j st1 hj hcl hst1 hdi Q1 sm1 hs1 go
      have so1 := same_of H Q.kept sm1
      refine Q1.malloc H X.mal X.room hst1.1 (n := 24) hdi (by decide) hs1 fun st2 σ2 own2 hc Q2 ha ↦ ?_
      have hrs2 : (asked j).regions (ghosts m0 [0, 0, reg st2.data .rax]) = frameReg m0 :: [] := rfl
      have hj0 : j - 1 + 1 = j := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
      refine Q2.walk H X.placed (asked_ok j hj) (fs := []) (ms := []) (c := (0, 0)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil (ha.pc.trans hst1.2) ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h)
        (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp ↦ by simp only [wAsked, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> cases hp) (Reaches.refl _) ⟨fun st3 G3 hs3 _ ↦ ?_, fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
      · exact .done _ (stop _ (refusedAt (i := j - 1) G3 rfl rfl (.head _) ha (by rw [hj0]; exact hst1.2) (of_decide_eq_true (and_self_zero _ G3.conds.1).symm) (cause_of_null hc (of_decide_eq_true (and_self_zero _ G3.conds.1).symm)) hs3 hcl))
      have hnz : reg st2.data .rax ≠ 0 := of_decide_eq_false (and_self_zero _ G3.conds.1).symm
      obtain ⟨-, hal, rfl⟩ := hc.resolve_left fun h ↦ hnz h.1
      obtain ⟨Q3, sm3⟩ := hlv3 rfl
      obtain ⟨-, f3, -, r3, -, -⟩ := G3.live rfl
      have so3 := same_of H Q2.kept fun q hq ↦ sm3 q hq fun h ↦ absurd rfl h
      refine go st3 σ2 _ (G3.stop _ rfl) Q3 (hal 3 (by decide) (by decide)) r3.1 (fun r hr ↦ ?_) ((ha.frame.trans f3).mono rfl) (so1.trans (ha.blocks.trans (so3.sub fun _ h ↦ List.mem_cons_of_mem _ h))) (ha.reach.trans hs3)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [r3.2.2.1.trans (ha.regs .r12 rfl), r3.2.2.2.1.trans (ha.regs .r14 rfl), r3.2.2.2.2.1.trans (ha.regs .r15 rfl)]
    have lvm : ∀ b ∈ lvOwn g.D P lv, b ∈ lvOwn g.D P lv ++ restO B g u := fun b hb ↦ List.mem_append_left _ hb
    rcases hn with rfl | rfl
    · refine ⟨fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
      obtain ⟨Q1, sm1⟩ := hlv1 rfl
      obtain ⟨-, -, -, r1, -, -⟩ := G1.live rfl
      refine ask (j := 616) (.head _) (by decide +kernel) (G1.stop _ rfl) (by rw [r1.1]; rfl) Q1 (fun q hq ↦ sm1 q hq fun h ↦ absurd rfl h) hs1 fun st3 σ3 q p3 Q3 q8 rax3 r3 f3 o3 hs3 ↦ ?_
      have hqb : (q, 24) ∈ (q, 24) :: (lvOwn g.D P lv ++ restO B g u) := List.mem_cons_self
      have hnd3 := List.nodup_cons.mp (own_nodup Q3.kept)
      have hqc : (q, 24) ≠ ((lv i).ptr, 24 * (lv i).cap) := fun e ↦ hnd3.1 (e ▸ hcb')
      have hrs3 : one.regions (ghosts m0 [(lv i).ptr, q, 0, lwk 0 x, lwk 1 x, lwk 2 x]) = frameReg m0 :: [((lv i).ptr, 24), (q, 24)] := rfl
      have a4 := own_apart Q3.kept hqb (List.mem_cons_of_mem _ hcb') hqc
      have er14 : reg st1.data .r14 = (lv i).ptr := r1.2.2.1.trans (ptr0 (i := 1) hrs rfl)
      refine Q3.walk H X.placed one_ok (fs := []) (ms := (List.range 3).map fun i ↦ ⟨1, 8 * i, 8, .var (21 + i)⟩) (c := (q, 24)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs3 (fun r hr ↦ ?_) (List.pairwise_pair.mpr ?_) p3
        ⟨rax3.trans (ptr0 (i := 1) hrs3 rfl).symm, ((r3 .r14 (.tail _ (.head _))).trans er14).trans (ptr0 (i := 0) hrs3 rfl).symm, trivial⟩ trivial (fun w hw ↦ ?_) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
        (.inr ⟨hqb, fun h ↦ hnd3.1 (List.mem_append_right _ h)⟩) (fun w hw p hp b n hb z hz ↦ by rw [List.mem_singleton.mp hw] at hp; rw [List.mem_singleton.mp hp, hrs3] at hb; cases hb; exact hz) hs3 ⟨fun st4 G4 hs4 hlv4 ↦ ?_, trivial⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have := (own_seen H Q3.kept (List.mem_cons_of_mem _ hcb')).part (o := 0) (k := 24) (by simp only; omega) (by decide)
          rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
        · exact own_seen H Q3.kept hqb
      · unfold Apart at a4 ⊢; simp only at a4 ⊢; omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        have hj := List.mem_range.mp hj
        refine at_word (i := 0) hrs3 rfl (.of ((limb j (by omega)).of_agree fun z hz ↦ o3 _ hcb' _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by simp only; omega))) ?_) rfl
        interval_cases j <;> rfl
      obtain ⟨Q4, sm4⟩ := hlv4 rfl
      obtain ⟨-, -, -, r4, -, z4⟩ := G4.live rfl
      have hk4 : OwnSame (lvOwn g.D P lv ++ restO B g u) st3.data.dmem st4.data.dmem := fun b hb z hz ↦ sm4 z (Q3.kept.own_stk H (List.mem_cons_of_mem _ hb) hz) fun _ hx ↦ hnd3.1 (own_eq Q3.kept (List.mem_cons_of_mem _ hb) hqb hz hx ▸ hb)
      have hw4 : ∀ j < 3, Runtime.WordAt st4.data.dmem (q + BitVec.ofNat 64 (8 * j)) 8 (lwk j x).toNat := fun j hj ↦ by
        interval_cases j
        · exact mem_of_allOf z4 (a := (2, 0, .var 21)) (.head _) _ 24 (by rw [hrs3]; rfl)
        · exact mem_of_allOf z4 (a := (2, 8, .var 22)) (.tail _ (.head _)) _ 24 (by rw [hrs3]; rfl)
        · exact mem_of_allOf z4 (a := (2, 16, .var 23)) (.tail _ (.tail _ (.head _))) _ 24 (by rw [hrs3]; rfl)
      refine rooted_built X (x := x) ⟨G4.stop _ rfl, Q4, t.lev.keep ((o3.trans hk4).sub lvm), ?_, r4.1.trans (ptr0 (i := 1) hrs3 rfl), r4.2.2.1.trans ((r3 .r12 (.head _)).trans r1.2.1)⟩ (by omega) q8 hh hr0 b464 b576 hs4 fun st5 lv5 xs5 F5 hs5 ↦ cont st5 σ3 lines lv5 xs5 F5 hs5
      refine esAt_of_words (own_live Q4.kept hqb).2.1 fun e he m hm ↦ ?_
      obtain rfl : e = 0 := by simp at he; exact he
      rw [Nat.mul_zero, Nat.zero_add]
      exact hw4 m hm
    · refine ⟨fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
      obtain ⟨Q1, sm1⟩ := hlv1 rfl
      obtain ⟨-, -, -, r1, w1, -⟩ := G1.live rfl
      refine ask (j := 1130) (.tail _ (.head _)) (by decide +kernel) (G1.stop _ rfl) (by rw [r1.1]; rfl) Q1 (fun q hq ↦ sm1 q hq fun h ↦ absurd rfl h) hs1 fun st3 σ3 q p3 Q3 q8 rax3 r3 f3 o3 hs3 ↦ ?_
      obtain ⟨w224, w232, w160, w168, -⟩ := w1
      refine hroot (x := x) (y := y) ⟨p3, Q3, t.lev.keep (o3.sub lvm), rax3, (r3 .r12 (.head _)).trans r1.2.1, (r3 .r15 (.tail _ (.tail _ (.head _)))).trans r1.2.2.2.1, (r3 .r14 (.tail _ (.head _))).trans r1.2.2.1, f3.word rfl (by decide) w224, f3.word rfl (by decide) w232, f3.word rfl (by decide) w160,
        f3.word rfl (by decide) w168⟩ hs3 fun st4 F4 hs4 ↦ rooted_built X F4 (by omega) q8 hh hr0 b464 b576 hs4 fun st5 lv5 xs5 F5 hs5 ↦ cont st5 σ3 lines lv5 xs5 F5 hs5

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.to_built
