module

public import ProverAsm.Bus.X64.Products.Build.Start
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Facts
import ProverAsm.Model.Gkr.Products.Levels
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A tree's levels: the stored ones come into the `Vec` (510 to 603 or 641)

The leaves are level 0, the fours level 2 and the sixteens level 4, if the tree has these levels; if not, their blocks are freed.

- `Top i`: the state at the loop's head (641), or behind the loop (603) if there is no level `i + 2`, with the even levels up to `i` made.
- `to_top`: the stretch from the `Vec` of empty levels to there.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The blocks that stay while the levels are built: the tree's runs of ones, and the head's other ones. -/
def restO (B : Bufs) (g : ProductsArgs) (u : Fin 3) : List (BitVec 64 × Nat) := (bufOf (g.bufs u).ones).block 16 ++ rest B g u

section
variable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData)

/-- **At the loop's head or behind the loop**, from the memory `h0`: the even levels up to `i` are made. -/
structure Top (k : Nat) (B : Bufs) (u : Fin 3) (P : BitVec 64) (h0 : MachineData) (lines : Nat → BitVec 64 × Nat) (i : Nat) (lv : Nat → Buf) (xs : Nat → List E) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + if i + 2 ≤ g.D then 641 else 603)
  even : i % 2 = 0
  le : i ≤ g.D
  hold : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrC (restO B g u) h0.dmem lines (depth m0) (lvOwn g.D P lv ++ restO B g u) σ' st.data
  lev : Lev g.D st.data.dmem P lv xs
  has : Has g u (fun j ↦ j % 2 = 0 ∧ j ≤ i) lv xs
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  rax : reg st.data .rax = BitVec.ofNat 64 g.D
  r15 : reg st.data .r15 = BitVec.ofNat 64 (2 ^ 59)
  w224 : i + 2 ≤ g.D → FW m0 st.data 224 (i + 2)

end

/-- **A buffer that holds `xs`.** -/
structure Src (d : DataMem) (b : Buf) (xs : List E) : Prop where
  le : xs.length ≤ b.cap
  small : b.cap < 2 ^ 63
  ne : b.ptr ≠ 0
  aligned : b.ptr.toNat % 8 = 0
  val : EsAt d b.ptr xs

end

public section

theorem Src.at {d : DataMem} {b : Buf} {xs : List E} (h : Src d b xs) {a : BitVec 64} (h1 : WordAt d a 8 b.cap) (h2 : WordAt d (off a 8) 8 b.ptr.toNat) (h3 : WordAt d (off a 16) 8 xs.length) : b.At d a xs.length :=
  ⟨usizeAt_of_wordAt h1 (word_lt h1), usizeAt_of_wordAt h2 (word_lt h2), usizeAt_of_wordAt h3 (word_lt h3), h.le, h.small, h.ne, h.aligned⟩

theorem Src.keep {own : List (BitVec 64 × Nat)} {d d' : DataMem} {b : Buf} {xs : List E} (h : Src d b xs) (ho : OwnSame own d d') (hb : ∀ x ∈ b.block 24, x ∈ own) : Src d' b xs :=
  ⟨h.le, h.small, h.ne, h.aligned, Ag.es h.val (Buf.ag ho hb h.le)⟩

/-- The three stored levels of a `Leaves`. -/
theorem leaf_srcs {d : DataMem} {p : BitVec 64} {b : LeavesBufs} {l : LeafVecs} (h : LeavesAt d p b l) : Src d (bufOf b.values) l.values ∧ Src d (bufOf b.fours) l.fours ∧ Src d (bufOf b.sixteens) l.sixteens := by
  obtain ⟨⟨⟨⟨c1, a1, -, -, v1⟩, e1⟩, a1'⟩, ⟨⟨⟨c2, a2, -, -, v2⟩, e2⟩, a2'⟩, ⟨⟨⟨c3, a3, -, -, v3⟩, e3⟩, a3'⟩, -⟩ := h
  have q1 := ProverAsm.Bus.X64.Products.UsizeAt.unique a1 a1'; have q2 := ProverAsm.Bus.X64.Products.UsizeAt.unique a2 a2'; have q3 := ProverAsm.Bus.X64.Products.UsizeAt.unique a3 a3'
  subst q1 q2 q3
  exact ⟨⟨v1.1, v1.2.1, v1.2.2.1, v1.2.2.2, e1⟩, ⟨v2.1, v2.2.1, v2.2.2.1, v2.2.2.2, e2⟩, ⟨v3.1, v3.2.1, v3.2.2.1, v3.2.2.2, e3⟩⟩

theorem block_nil {b : Buf} {z : Nat} (h : b.cap = 0) : b.block z = [] := by rw [Buf.block, ite_eq_left h]
theorem block_one {b : Buf} {z : Nat} (h : b.cap ≠ 0) : b.block z = [(b.ptr, z * b.cap)] := by rw [Buf.block, ite_eq_right h]

/-- The code's test of a number for zero. -/
theorem zero_num {n : Nat} (hn : n < 2 ^ 64) {b : Bool} (h : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = b) : b = decide (n = 0) := by
  rw [and_self_zero _ h, decide_eq_decide]
  exact ⟨fun e ↦ by rw [← nat64 hn, e]; rfl, fun e ↦ by rw [e]; rfl⟩

/-- Blocks change places. -/
theorem perm3 {a b c d e : List (BitVec 64 × Nat)} : ((a ++ (b ++ (c ++ d))) ++ e).Perm (b ++ (c ++ (a ++ (d ++ e)))) := by
  rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {own hold : List (BitVec 64 × Nat)} {B : Bufs} {R : MachineState → Prop}

local notation "Cx'" => Cx rt S Sr σ T pool wp tb cell sc g m0 k
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0
local notation "Top'" => Top rt S σ T pool wp tb cell sc g m0 k

/-- Three words of region 1 that a walk wrote are a `Vec`'s. -/
theorem vec_at {A : Cut2} {gs : Nat → BitVec 64} {m m' : MachineData} {P : BitVec 64} {n o v : Nat} {ws : List (Nat × Nat × Sym)} (hb : (A.regions gs)[1]? = some (P, n))
    (h : AllOf (fun x ↦ ∀ b n, (A.regions gs)[x.1]? = some (b, n) → WordAt m'.dmem (b + BitVec.ofNat 64 x.2.1) 8 (x.2.2.eval (A.envAt k gs m)).toNat) ws) (hs : ∀ x ∈ vecW o v, x ∈ ws) {b : Buf} {xs : List E} (hv : Src m'.dmem b xs)
    (h1 : gs v = BitVec.ofNat 64 b.cap) (h2 : gs (v + 1) = b.ptr) (h3 : gs (v + 2) = BitVec.ofNat 64 xs.length) : b.At m'.dmem (off P o) xs.length := by
  have w1 : Runtime.WordAt _ _ 8 (gs v).toNat := mem_of_allOf h (hs (1, o, .var v) (.head _)) P n hb
  have w2 : Runtime.WordAt _ _ 8 (gs (v + 1)).toNat := mem_of_allOf h (hs (1, o + 8, .var (v + 1)) (.tail _ (.head _))) P n hb
  have w3 : Runtime.WordAt _ _ 8 (gs (v + 2)).toNat := mem_of_allOf h (hs (1, o + 16, .var (v + 2)) (.tail _ (.tail _ (.head _)))) P n hb
  have c1 := hv.small
  have c2 := hv.le
  rw [h1, nat64 (by omega)] at w1
  rw [h2] at w2
  rw [h3, nat64 (by omega)] at w3
  refine hv.at w1 ?_ ?_
  · rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact w2
  · rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact w3

/-- The bytes of the levels across a walk that writes the `Vec`s of some of them. -/
theorem lev_same {A : Cut2} {gs : Nat → BitVec 64} {m m' : MachineData} {P : BitVec 64} {D : Nat} {lv : Nat → Buf} (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0)
    (hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines own m) (ho : ∀ x ∈ lvOwn D P lv, x ∈ own) {wr : List (Nat × Nat × Nat)} (J : List Nat) (hb : (A.regions gs)[1]? = some (P, 24 * (D + 1)))
    (hw : ∀ p ∈ wr, ∃ j ∈ J, p = (1, 24 * j, 24 * j + 24))
    (h : ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ wr, ∀ b n, (A.regions gs)[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → m'.dmem.get? q = m.dmem.get? q) :
    ∀ q, InRegions (lvOwn D P lv) q → (∀ j ∈ J, ¬ (P.toNat + 24 * j ≤ q.toNat ∧ q.toNat < P.toNat + 24 * j + 24)) → m'.dmem.get? q = m.dmem.get? q := fun q ⟨x, hx, hq⟩ hj ↦
  h q (hk.own_stk H (ho x hx) hq) fun p hp b n hb' hx' ↦ by
    obtain ⟨j, hjm, rfl⟩ := hw p hp
    rw [hb] at hb'
    cases hb'
    exact hj j hjm (by simp only at hx'; omega)

theorem same_of (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) {m m' : MachineData} {f : Nat} (hk : KeptAt rt S σ T pool wp tb cell sc f (taken g) (g.regions m0) m0 σ' lines own m)
    (h : ∀ q, ¬ scratchRet m0 S q → m'.dmem.get? q = m.dmem.get? q) : OwnSame own m.dmem m'.dmem := fun _ hb q hq ↦ h q (hk.own_stk H hb hq)

/-- The levels' blocks are off their `Vec`. -/
theorem lv_apart {m : MachineData} {f : Nat} (hk : KeptAt rt S σ T pool wp tb cell sc f (taken g) (g.regions m0) m0 σ' lines own m) {D : Nat} {P : BitVec 64} {lv : Nat → Buf} (ho : ∀ x ∈ lvOwn D P lv, x ∈ own) (hnd : (lvOwn D P lv).Nodup) :
    ∀ x ∈ lvBlocks D lv, ∀ q, InRange x.1 x.2 q → ¬ InRange P (24 * (D + 1)) q := fun x hx q h1 h2 ↦ by
  have e := own_eq hk (ho _ (List.mem_cons_of_mem _ hx)) (b' := (P, 24 * (D + 1))) (ho _ List.mem_cons_self) h1 h2
  exact (List.nodup_cons.mp hnd).1 (e ▸ hx)

theorem sixteens_of (X : Cx') (u : Fin 3) : LeavesOf (g.P u) g.D (g.leaves u) := (X.call.pre.2.2.2.2.2.1 u).2

set_option maxHeartbeats 800000 in
/-- **The sixteens come into the `Vec`, or are freed** (566 to 603 or 641). -/
theorem from566 (X : Cx') (u : Fin 3) {P : BitVec 64} {lv : Nat → Buf} {xs : Nat → List E} (hpc : st.pc = Host.addrOf (k + 566))
    (Q : Hold' wrC (restO B g u) h0.dmem lines (depth m0) ((bufOf (g.bufs u).sixteens).block 24 ++ (lvOwn g.D P lv ++ restO B g u)) σ' st.data) (hl : Lev g.D st.data.dmem P lv xs) (hh : Has g u (fun j ↦ j % 2 = 0 ∧ j ≤ lowOf g.D) lv xs)
    (hv : Src st.data.dmem (bufOf (g.bufs u).sixteens) (g.leaves u).sixteens) (w464 : FW m0 h0 464 P.toNat) (w120 : FW m0 h0 120 g.D) (w48 : FW m0 st.data 48 (g.bufs u).sixteens.1.toNat) (w56 : FW m0 st.data 56 (g.leaves u).sixteens.length)
    (rax : reg st.data .rax = BitVec.ofNat 64 g.D) (r14 : reg st.data .r14 = BitVec.ofNat 64 (lowOf g.D)) (r12 : reg st.data .r12 = BitVec.ofNat 64 (g.bufs u).sixteens.2) (r15 : reg st.data .r15 = BitVec.ofNat 64 (2 ^ 59)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' i lv' xs', Top' B u P h0 lines i lv' xs' σ'' st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := X.home
  have hD := X.call.small
  have hD0 := X.pos
  have hsy : "free" ∈ runtimeSyms := by decide
  have e464 := Q.frame.word (o := 464) (by decide) (by decide) w464
  have e120 := Q.frame.word (o := 120) (by decide) (by decide) w120
  have hsm : (g.bufs u).sixteens.2 < 2 ^ 63 := hv.small
  have hle : (g.leaves u).sixteens.length ≤ (g.bufs u).sixteens.2 := hv.le
  have hpb : (P, 24 * (g.D + 1)) ∈ (bufOf (g.bufs u).sixteens).block 24 ++ (lvOwn g.D P lv ++ restO B g u) := List.mem_append_right _ List.mem_cons_self
  let vs : List (BitVec 64) := [P, gotAddr "free", 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 (g.bufs u).sixteens.2, (g.bufs u).sixteens.1, BitVec.ofNat 64 (g.leaves u).sixteens.length]
  have hrs : (place4 g.D).regions (ghosts m0 vs) = frameReg m0 :: [(P, 24 * (g.D + 1)), (gotAddr "free", 8)] := rfl
  have hr : ∀ r ∈ [(P, 24 * (g.D + 1)), (gotAddr "free", 8)], Seen S m0 st.data.dmem r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [own_seen H Q.kept hpb, got_seen H Q.kept hsy]
  have hp : [(P, 24 * (g.D + 1)), (gotAddr "free", 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_pair.mpr (by
    have := got_own Q.kept hsy hpb
    unfold Apart at this ⊢
    exact this.symm)
  have hx : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval ((place4 g.D).envAt k (ghosts m0 vs) st.data)) [(.rax, .lit g.D), (.r12, .var 26), (.r14, .lit (if g.D = 1 then 0 else 2))] := ⟨rax, r12, r14, trivial⟩
  have hf : AllOf (fun x : Nat × Sym ↦ Runtime.WordAt st.data.dmem (gf m0 x.1) 8 (x.2.eval ((place4 g.D).envAt k (ghosts m0 vs) st.data)).toNat) [(464, .ptr 1 0), (48, .var 27), (56, .var 28), (120, .lit g.D)] :=
    ⟨at_ptr (i := 0) hrs rfl e464, w48, at_num w56, at_num e120, trivial⟩
  have hm : ∀ w ∈ [(⟨2, 0, 8, .label "free"⟩ : Write)] ++ (if 4 ≤ g.D then [⟨1, 96, 8, .lit 0⟩] else []), ByteWord st.data.dmem (((place4 g.D).envAt k (ghosts m0 vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval ((place4 g.D).envAt k (ghosts m0 vs) st.data)) := fun w hw ↦ by
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]
      exact at_word (i := 1) hrs rfl (by rw [BitVec.add_zero]; exact got_label Q.kept hsy) rfl
    · split at hw
      · rename_i h4
        rw [List.mem_singleton.mp hw]
        obtain ⟨e1, e2⟩ := (hh 4 h4).2 (by unfold lowOf; split <;> omega)
        have := (hl.hdr 4 h4).cap
        rw [e1] at this
        exact at_word (i := 0) hrs rfl (.ofNat (wordAt_of_usizeAt this)) rfl
      · cases hw
  have hw := place4_ok g.D (by omega) hD0
  by_cases h4 : g.D < 4
  · rw [wPlace4, ite_eq_left h4] at hw
    have hlow : ¬ lowOf g.D + 2 ≤ g.D := by unfold lowOf; split <;> omega
    refine Q.walk H X.placed hw (fs := [(464, .ptr 1 0), (48, .var 27), (56, .var 28), (120, .lit g.D)]) (c := (0, 0)) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs hr hp hpc hx hf hm ⟨base_at (i := 1) hrs rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl)
      (fun w hw p hp ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> cases hp) hs ⟨fun st1 G1 hs1 hlv1 ↦ ?_, fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
    · obtain ⟨Q1, sm⟩ := hlv1 rfl
      obtain ⟨-, -, -, r1, w1, -⟩ := G1.live rfl
      have h0c : (g.bufs u).sixteens.2 = 0 := of_decide_eq_true (zero_num (by omega) G1.conds.1).symm
      rw [block_nil (b := bufOf (g.bufs u).sixteens) h0c, List.nil_append] at Q1
      have so := same_of H Q.kept fun q hq ↦ sm q hq fun h ↦ absurd rfl h
      refine cont st1 σ' (lowOf g.D) lv xs ⟨by rw [ite_eq_right hlow]; exact G1.stop _ rfl, by unfold lowOf; split <;> rfl, by unfold lowOf; split <;> omega, Q1, hl.keep (so.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)), hh, r1.1, r1.2.1,
        r1.2.2.2.1.trans r15, fun h ↦ absurd h hlow⟩ hs1
    · obtain ⟨Q1, sm⟩ := hlv1 rfl
      obtain ⟨-, -, -, r1, -, -⟩ := G1.live rfl
      have h0c : (g.bufs u).sixteens.2 ≠ 0 := of_decide_eq_false (zero_num (by omega) G1.conds.1).symm
      have so := same_of H Q.kept fun q hq ↦ sm q hq fun h ↦ absurd rfl h
      rw [block_one (b := bufOf (g.bufs u).sixteens) h0c] at Q1
      refine Hold.free (c := ((g.bufs u).sixteens.1, 24 * (g.bufs u).sixteens.2)) (own := lvOwn g.D P lv ++ restO B g u) H X.fre X.room Q1 (fun h ↦ (List.nodup_cons.mp (own_nodup Q1.kept)).1 (List.mem_append_right (lvOwn g.D P lv) h)) (G1.stop _ rfl).1 r1.1 hs1 fun st2 σ2 Q2 ha ↦ ?_
      have hpc2 : st2.pc = Host.addrOf (k + 574) := ha.pc.trans (G1.stop _ rfl).2
      have hrs2 : (small g.D).regions (ghosts m0 []) = frameReg m0 :: [] := rfl
      refine Q2.walk H X.placed (small_ok g.D h4 hD0) (fs := [(120, .lit g.D)]) (c := (0, 0)) (bs := []) (bd := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil hpc2 ⟨(ha.regs .r14 rfl).trans r1.2.1, trivial⟩ ⟨at_num (Q2.frame.word rfl (Nat.le_of_ble_eq_true rfl) w120), trivial⟩ (fun _ h ↦ by cases h) trivial trivial
        (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp ↦ by rw [List.mem_singleton.mp hw] at hp; cases hp) ha.reach ⟨fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
      obtain ⟨Q3, sm3⟩ := hlv3 rfl
      obtain ⟨-, -, -, r3, -, -⟩ := G3.live rfl
      have so3 := same_of H Q2.kept fun q hq ↦ sm3 q hq fun h ↦ absurd rfl h
      refine cont st3 σ2 (lowOf g.D) lv xs ⟨by rw [ite_eq_right hlow]; exact G3.stop _ rfl, by unfold lowOf; split <;> rfl, by unfold lowOf; split <;> omega, Q3, ?_, hh, r3.1, r3.2.1,
        r3.2.2.2.1.trans ((ha.regs .r15 rfl).trans (r1.2.2.2.1.trans r15)), fun h ↦ absurd h hlow⟩ hs3
      exact ((hl.keep (so.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb))).keep (ha.blocks.sub fun b hb ↦ List.mem_append_left _ hb)).keep (so3.sub fun b hb ↦ List.mem_append_left _ hb)
  · rw [wPlace4, ite_eq_right h4] at hw
    have hlow : lowOf g.D = 2 := by unfold lowOf; exact ite_eq_right (by omega)
    have hnd := own_nodup Q.kept
    have hnot : (P, 24 * (g.D + 1)) ∉ restO B g u := fun h ↦ (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (List.mem_append_right _ h)
    refine Q.walk H X.placed hw (fs := [(464, .ptr 1 0), (48, .var 27), (56, .var 28), (120, .lit g.D)]) (c := (P, 24 * (g.D + 1))) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs hr hp hpc hx hf hm ⟨base_at (i := 1) hrs rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨hpb, hnot⟩)
      (fun w hw p hp b n hb q hq ↦ ?_) hs ⟨fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
    · rw [List.mem_singleton.mp hw] at hp
      rw [List.mem_singleton.mp hp, hrs] at hb
      cases hb
      exact hq
    obtain ⟨Q1, sm⟩ := hlv1 rfl
    obtain ⟨-, -, q1, r1, w1, z1⟩ := G1.live rfl
    have e4 := (hh 4 (by omega)).2 (by omega)
    have hv1 : Src st1.data.dmem (bufOf (g.bufs u).sixteens) (g.leaves u).sixteens := hv.keep (own := (bufOf (g.bufs u).sixteens).block 24) (fun b hb q hq ↦ sm q (Q.kept.own_stk H (List.mem_append_left _ hb) hq) fun _ hx ↦
      (List.nodup_append.mp hnd).2.2 b hb _ List.mem_cons_self (own_eq Q.kept (List.mem_append_left _ hb) hpb hq hx)) fun _ h ↦ h
    have hlv := own_live Q.kept hpb
    have hs' := lev_same (D := g.D) (lv := lv) H Q.kept (fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) (wr := [(1, 96, 120)]) [4] (by rw [hrs]; rfl) (fun p hp ↦ ⟨4, .head _, List.mem_singleton.mp hp⟩) q1
    have hl1 : Lev g.D st1.data.dmem P (Function.update lv 4 (bufOf (g.bufs u).sixteens)) (Function.update xs 4 (g.leaves u).sixteens) :=
      hl.change hlv.2.2.2.2.2 (J := [4]) (fun j hj ↦ by rw [List.mem_singleton.mp hj]; omega) (fun i hi ↦ have hne : i ≠ 4 := fun e ↦ hi (e ▸ List.mem_singleton_self _); ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩)
        (fun j hj ↦ by
          rw [List.mem_singleton.mp hj, Function.update_self, Function.update_self]
          exact ⟨vec_at (v := 26) (by rw [hrs]; rfl) z1 (fun _ h ↦ h) hv1 rfl rfl rfl, hv1.val⟩) hs' (lv_apart Q.kept (fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1)
    refine cont st1 σ' 4 _ _ ⟨?_, rfl, by omega, Q1.perm ?_, hl1, hh.set ((sixteens_of X u).2.2.2.1 (by omega)) fun i _ ↦ ?_, r1.1, r1.2.1, r1.2.2.2.1.trans r15, fun _ ↦ w1.1⟩ hs1
    · rw [G1.stop _ rfl]
      by_cases h6 : g.D < 6
      · rw [ite_eq_left h6, ite_eq_right (by omega)]
      · rw [ite_eq_right h6, ite_eq_left (by omega)]
    · rw [← List.append_assoc]
      exact (lvOwn_set (by omega) e4.1 _).append_right _
    · omega

set_option maxHeartbeats 800000 in
/-- **The stored levels come into the `Vec`** (510 to 603 or 641). -/
theorem to_top (X : Cx') (u : Fin 3) {P : BitVec 64} (hpc : st.pc = Host.addrOf (k + 510)) {W0 : List (Nat × Nat)} {d : DataMem}
    (Q : Hold' W0 ((g.bufs u).blocks ++ rest B g u) d lines (depth m0) ((P, 24 * (g.D + 1)) :: ((g.bufs u).blocks ++ rest B g u)) σ' st.data) (hl : Lev g.D st.data.dmem P (fun _ ↦ noBuf) fun _ ↦ []) (F : Filled g m0 u P st.data)
    (w120 : FW m0 st.data 120 g.D) (hv : Src st.data.dmem (bufOf (g.bufs u).values) (g.leaves u).values ∧ Src st.data.dmem (bufOf (g.bufs u).fours) (g.leaves u).fours ∧ Src st.data.dmem (bufOf (g.bufs u).sixteens) (g.leaves u).sixteens) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' i lv' xs', Top' B u P st.data lines i lv' xs' σ'' st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := X.home
  have hD := X.call.small
  have hD0 := X.pos
  have hsy : "free" ∈ runtimeSyms := by decide
  obtain ⟨hv0, hv2, hv4⟩ := hv
  have L0 := sixteens_of X u
  have he : lvOwn g.D P (fun _ ↦ noBuf) = [(P, 24 * (g.D + 1))] := lvOwn_empty
  -- the blocks, those that may be freed first
  have hk := Q.kept.perm (own' := (bufOf (g.bufs u).fours).block 24 ++ ((bufOf (g.bufs u).sixteens).block 24 ++ ((bufOf (g.bufs u).values).block 24 ++ (lvOwn g.D P (fun _ ↦ noBuf) ++ restO B g u)))) (by
    rw [he, bufs_blocks, restO, List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega)
  have Q0 : Hold' wrC (restO B g u) st.data.dmem lines (depth m0) _ σ' st.data := Hold.start hk Q.rbp fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hb)))
  have hnd := own_nodup Q0.kept
  have hpb : (P, 24 * (g.D + 1)) ∈ (bufOf (g.bufs u).fours).block 24 ++ ((bufOf (g.bufs u).sixteens).block 24 ++ ((bufOf (g.bufs u).values).block 24 ++ (lvOwn g.D P (fun _ ↦ noBuf) ++ restO B g u))) :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
  have hnd1 := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.1
  have hnd2 := (List.nodup_append.mp hnd1).2.1
  have hnot : (P, 24 * (g.D + 1)) ∉ restO B g u := fun h ↦ (List.nodup_append.mp hnd2).2.2 _ List.mem_cons_self _ h rfl
  have sm0 : (g.bufs u).values.2 < 2 ^ 63 := hv0.small
  have sm2 : (g.bufs u).fours.2 < 2 ^ 63 := hv2.small
  have sm4 : (g.bufs u).sixteens.2 < 2 ^ 63 := hv4.small
  have le0 : (g.leaves u).values.length ≤ (g.bufs u).values.2 := hv0.le
  have le2 : (g.leaves u).fours.length ≤ (g.bufs u).fours.2 := hv2.le
  let vs : List (BitVec 64) := [P, gotAddr "free", BitVec.ofNat 64 (g.bufs u).values.2, (g.bufs u).values.1, BitVec.ofNat 64 (g.leaves u).values.length, BitVec.ofNat 64 (g.bufs u).fours.2, (g.bufs u).fours.1, BitVec.ofNat 64 (g.leaves u).fours.length,
    BitVec.ofNat 64 (g.bufs u).sixteens.2]
  have hrs : (place g.D).regions (ghosts m0 vs) = frameReg m0 :: [(P, 24 * (g.D + 1)), (gotAddr "free", 8)] := rfl
  have hr : ∀ r ∈ [(P, 24 * (g.D + 1)), (gotAddr "free", 8)], Seen S m0 st.data.dmem r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [own_seen H Q0.kept hpb, got_seen H Q0.kept hsy]
  have hp : [(P, 24 * (g.D + 1)), (gotAddr "free", 8)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_pair.mpr (by
    have := got_own Q0.kept hsy hpb
    unfold Apart at this ⊢
    exact this.symm)
  have hx : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval ((place g.D).envAt k (ghosts m0 vs) st.data)) [(.r13, .ptr 1 0), (.r15, .var 22), (.r14, .var 25), (.r12, .var 26), (.rbx, c59)] :=
    ⟨F.r13.trans (ptr0 (i := 0) hrs rfl).symm, F.r15, F.r14, F.r12, F.rbx, trivial⟩
  have hf : AllOf (fun x : Nat × Sym ↦ Runtime.WordAt st.data.dmem (gf m0 x.1) 8 (x.2.eval ((place g.D).envAt k (ghosts m0 vs) st.data)).toNat) [(464, .ptr 1 0), (224, .var 20), (96, .var 21), (160, .var 23), (40, .var 24), (120, .lit g.D)] :=
    ⟨at_ptr (i := 0) hrs rfl F.w464, at_num F.w224, F.w96, at_num F.w160, F.w40, at_num w120, trivial⟩
  have hm : ∀ w ∈ [(⟨2, 0, 8, .label "free"⟩ : Write)] ++ (if 2 ≤ g.D then [⟨1, 48, 8, .lit 0⟩] else []), ByteWord st.data.dmem (((place g.D).envAt k (ghosts m0 vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval ((place g.D).envAt k (ghosts m0 vs) st.data)) := fun w hw ↦ by
    rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw]
      exact at_word (i := 1) hrs rfl (by rw [BitVec.add_zero]; exact got_label Q0.kept hsy) rfl
    · split at hw
      · rename_i h2
        rw [List.mem_singleton.mp hw]
        exact at_word (i := 0) hrs rfl (.ofNat (wordAt_of_usizeAt (hl.hdr 2 h2).cap)) rfl
      · cases hw
  have mark : ∀ {n : Nat} {b : Bool}, n < 2 ^ 63 → CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551615) = b → b = false := fun h1 h2 ↦ by
    rw [cmp_eq (by omega) (by decide) h2]; exact decide_eq_false (by omega)
  -- a leaf of the walk: the blocks' bytes
  have hlv := own_live Q0.kept hpb
  have src : ∀ {m : MachineData} {b : Buf} {xs : List E}, Src st.data.dmem b xs → (∀ x ∈ b.block 24, x ∈ (bufOf (g.bufs u).fours).block 24 ++ ((bufOf (g.bufs u).sixteens).block 24 ++ (bufOf (g.bufs u).values).block 24)) →
      (∀ q, ¬ scratchRet m0 S q → ¬ InRange P (24 * (g.D + 1)) q → m.dmem.get? q = st.data.dmem.get? q) → Src m.dmem b xs := fun hv hb h ↦ hv.keep (own := _) (fun b hb' q hq ↦ by
    have hb2 := hb b hb'
    have hm : b ∈ (bufOf (g.bufs u).fours).block 24 ++ ((bufOf (g.bufs u).sixteens).block 24 ++ ((bufOf (g.bufs u).values).block 24 ++ (lvOwn g.D P (fun _ ↦ noBuf) ++ restO B g u))) := by
      simp only [List.mem_append] at hb2 ⊢; tauto
    refine h q (Q0.kept.own_stk H hm hq) fun hx ↦ ?_
    have e := own_eq Q0.kept hm hpb hq hx
    subst e
    simp only [List.mem_append] at hb2
    rcases hb2 with hb2 | hb2 | hb2
    · exact (List.nodup_append.mp hnd).2.2 _ hb2 _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) rfl
    · exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 _ hb2 _ (List.mem_append_right _ List.mem_cons_self) rfl
    · exact (List.nodup_append.mp hnd1).2.2 _ hb2 _ List.mem_cons_self rfl) fun _ h ↦ h
  have hno : ∀ x ∈ lvOwn g.D P (fun _ ↦ noBuf), x ∈ (bufOf (g.bufs u).fours).block 24 ++ ((bufOf (g.bufs u).sixteens).block 24 ++ ((bufOf (g.bufs u).values).block 24 ++ (lvOwn g.D P (fun _ ↦ noBuf) ++ restO B g u))) :=
    fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))
  have hap := lv_apart Q0.kept hno (List.nodup_append.mp hnd2).1
  have none : Has g u (fun _ ↦ False) (fun _ ↦ noBuf) fun _ ↦ [] := fun i _ ↦ ⟨fun h ↦ h.elim, fun _ ↦ ⟨rfl, rfl⟩⟩
  have lay0 : StoresLevel (g.leaves u).values ((layersOf g u).getD 0 #[]) := by rw [layersOf, ProverAsm.Model.Gkr.getD_treeLayers _ _ _ (Nat.zero_le _)]; exact L0.2.1
  have hw := place_ok g.D (by omega) hD0
  by_cases h1 : g.D = 1
  · rw [wPlace, ite_eq_left h1] at hw
    have hlow : lowOf g.D = 0 := by unfold lowOf; exact ite_eq_left h1
    -- the one level
    have lev1 : ∀ {m : MachineData}, Src m.dmem (bufOf (g.bufs u).values) (g.leaves u).values → (bufOf (g.bufs u).values).At m.dmem (off P 0) (g.leaves u).values.length →
        (∀ q, InRegions (lvOwn g.D P fun _ ↦ noBuf) q → (∀ j ∈ [0], ¬ (P.toNat + 24 * j ≤ q.toNat ∧ q.toNat < P.toNat + 24 * j + 24)) → m.dmem.get? q = st.data.dmem.get? q) →
        Lev g.D m.dmem P (Function.update (fun _ ↦ noBuf) 0 (bufOf (g.bufs u).values)) (Function.update (fun _ ↦ []) 0 (g.leaves u).values) := fun h1 h2 h3 ↦
      hl.change hlv.2.2.2.2.2 (J := [0]) (fun j hj ↦ by rw [List.mem_singleton.mp hj]; exact Nat.zero_le _) (fun i hi ↦ have hne : i ≠ 0 := fun e ↦ hi (e ▸ List.mem_singleton_self _); ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩)
        (fun j hj ↦ by rw [List.mem_singleton.mp hj, Function.update_self, Function.update_self]; exact ⟨h2, h1.val⟩) h3 hap
    have has1 : Has g u (fun j ↦ j % 2 = 0 ∧ j ≤ lowOf g.D) (Function.update (fun _ ↦ noBuf) 0 (bufOf (g.bufs u).values)) (Function.update (fun _ ↦ []) 0 (g.leaves u).values) :=
      none.set (b := bufOf (g.bufs u).values) lay0 fun i _ ↦ by show i % 2 = 0 ∧ i ≤ lowOf g.D ↔ False ∨ i = 0; rw [hlow]; exact ⟨fun h ↦ .inr (Nat.le_zero.mp h.2), fun h ↦ h.elim False.elim fun e ↦ by rw [e]; exact ⟨rfl, le_rfl⟩⟩
    have pm : ((bufOf (g.bufs u).sixteens).block 24 ++ (lvOwn g.D P (Function.update (fun _ ↦ noBuf) 0 (bufOf (g.bufs u).values)) ++ restO B g u)).Perm
        ((bufOf (g.bufs u).sixteens).block 24 ++ ((bufOf (g.bufs u).values).block 24 ++ (lvOwn g.D P (fun _ ↦ noBuf) ++ restO B g u))) := by
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc]
      exact (lvOwn_set (lv := fun _ ↦ noBuf) (Nat.zero_le _) rfl _).append_right _
    refine Q0.walk H X.placed hw (fs := [(464, .ptr 1 0), (224, .var 20), (96, .var 21), (160, .var 23), (40, .var 24), (120, .lit g.D)]) (c := (P, 24 * (g.D + 1))) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs hr hp hpc hx hf hm ⟨base_at (i := 1) hrs rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨hpb, hnot⟩)
      (fun w hw p hp b n hb q hq ↦ ?_) hs ⟨fun st1 G1 _ _ ↦ ?_, fun st1 G1 _ _ ↦ ?_, fun st1 G1 _ _ ↦ ?_, fun st1 G1 hs1 hlv1 ↦ ?_, fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl | rfl) | rfl | rfl <;> first | (cases hp; done) | (rw [List.mem_singleton.mp hp, hrs] at hb; cases hb; exact hq)
    · exact absurd (mark sm2 G1.conds.1) (by decide)
    · exact absurd (mark sm4 G1.conds.1) (by decide)
    · have : (!(CmpOp.eq.apply .W64 (BitVec.ofNat 64 (g.bufs u).sixteens.2) (BitVec.ofNat 64 18446744073709551615))) = false := G1.conds.1
      rw [mark sm4 rfl] at this
      cases this
    · obtain ⟨Q1, sm⟩ := hlv1 rfl
      obtain ⟨-, f1, q1, r1, -, z1⟩ := G1.live rfl
      have h0c : (g.bufs u).fours.2 = 0 := of_decide_eq_true (zero_num (by omega) G1.conds.1).symm
      have sm : ∀ q, ¬ scratchRet m0 S q → ¬ InRange P (24 * (g.D + 1)) q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ sm q h1 fun _ ↦ h2
      have hv0' := src hv0 (fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ hx)) sm
      have hs' := lev_same (D := g.D) (lv := fun _ ↦ noBuf) H Q0.kept hno (wr := [(1, 0, 24)]) [0] (by rw [hrs]; rfl) (fun p hp ↦ ⟨0, .head _, List.mem_singleton.mp hp⟩) q1
      rw [block_nil (b := bufOf (g.bufs u).fours) h0c, List.nil_append] at Q1
      exact from566 X u (G1.stop _ rfl) (Q1.perm pm) (lev1 hv0' (vec_at (v := 20) (by rw [hrs]; rfl) z1 (fun _ h ↦ h) hv0' rfl rfl rfl) hs') has1 (src hv4 (fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) sm) F.w464 w120
        (f1.word rfl (by decide) F.w48) (f1.word rfl (by decide) F.w56) r1.1 (by rw [hlow]; exact r1.2.1) r1.2.2.1 r1.2.2.2.1 hs1 cont
    · obtain ⟨Q1, sm⟩ := hlv1 rfl
      obtain ⟨-, f1, q1, r1, -, z1⟩ := G1.live rfl
      have h0c : (g.bufs u).fours.2 ≠ 0 := of_decide_eq_false (zero_num (by omega) G1.conds.1).symm
      have sm : ∀ q, ¬ scratchRet m0 S q → ¬ InRange P (24 * (g.D + 1)) q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ sm q h1 fun _ ↦ h2
      have hv0' := src hv0 (fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ hx)) sm
      have hv4' := src hv4 (fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) sm
      have hs' := lev_same (D := g.D) (lv := fun _ ↦ noBuf) H Q0.kept hno (wr := [(1, 0, 24)]) [0] (by rw [hrs]; rfl) (fun p hp ↦ ⟨0, .head _, List.mem_singleton.mp hp⟩) q1
      have hl1 := lev1 hv0' (vec_at (v := 20) (by rw [hrs]; rfl) z1 (fun _ h ↦ h) hv0' rfl rfl rfl) hs'
      have Q1 := Q1.perm (List.Perm.append_left _ pm)
      rw [block_one (b := bufOf (g.bufs u).fours) h0c] at Q1
      refine Hold.free (c := ((g.bufs u).fours.1, 24 * (g.bufs u).fours.2)) (own := (bufOf (g.bufs u).sixteens).block 24 ++ (lvOwn g.D P (Function.update (fun _ ↦ noBuf) 0 (bufOf (g.bufs u).values)) ++ restO B g u)) H X.fre X.room Q1
        (fun h ↦ (List.nodup_cons.mp (own_nodup Q1.kept)).1 (List.mem_append_right ((bufOf (g.bufs u).sixteens).block 24) (List.mem_append_right (lvOwn g.D P (Function.update (fun _ ↦ noBuf) 0 (bufOf (g.bufs u).values))) h))) (G1.stop _ rfl).1 r1.1 hs1 fun st2 σ2 Q2 ha ↦ ?_
      have hpc2 : st2.pc = Host.addrOf (k + 528) := ha.pc.trans (G1.stop _ rfl).2
      have hrs2 : first.regions (ghosts m0 [0, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 (g.bufs u).sixteens.2]) = frameReg m0 :: [] := rfl
      have fw2 : ∀ {o v : Nat}, clear [] o = true → o + 8 ≤ 3072 → FW m0 st.data o v → FW m0 st2.data o v := fun h1 h2 h3 ↦ ha.frame.word h1 h2 (f1.word h1 h2 h3)
      refine Q2.walk H X.placed first_ok (fs := [(120, .lit 1)]) (c := (0, 0)) (bs := []) (bd := []) (ms := []) ⟨rfl, rfl, rfl, rfl⟩ hrs2 (fun _ h ↦ by cases h) .nil hpc2 ⟨(ha.regs .r12 rfl).trans r1.2.1, trivial⟩ ⟨at_num (h1 ▸ fw2 rfl (Nat.le_of_ble_eq_true rfl) w120), trivial⟩
        (fun _ h ↦ by cases h) trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp ↦ by simp only [wFirst, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> cases hp) ha.reach
        ⟨fun st3 G3 _ _ ↦ ?_, fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
      · have : (!(CmpOp.eq.apply .W64 (BitVec.ofNat 64 (g.bufs u).sixteens.2) (BitVec.ofNat 64 18446744073709551615))) = false := G3.conds.1
        rw [mark sm4 rfl] at this
        cases this
      obtain ⟨Q3, sm3⟩ := hlv3 rfl
      obtain ⟨-, f3, -, r3, -, -⟩ := G3.live rfl
      have so := ha.blocks.trans (same_of H Q2.kept fun q hq ↦ sm3 q hq fun h ↦ absurd rfl h)
      exact from566 X u (G3.stop _ rfl) Q3 (hl1.keep (so.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb))) has1 (hv4'.keep so fun b hb ↦ List.mem_append_left _ hb) F.w464 w120
        (f3.word rfl (by decide) (fw2 rfl (by decide) F.w48)) (f3.word rfl (by decide) (fw2 rfl (by decide) F.w56)) (by rw [h1]; exact r3.1) (by rw [hlow]; exact r3.2.2.1) r3.2.1 (r3.2.2.2.2.1.trans ((ha.regs .r15 rfl).trans r1.2.2.1)) hs3 cont
  · rw [wPlace, ite_eq_right h1] at hw
    have hlow : lowOf g.D = 2 := by unfold lowOf; exact ite_eq_right h1
    refine Q0.walk H X.placed hw (fs := [(464, .ptr 1 0), (224, .var 20), (96, .var 21), (160, .var 23), (40, .var 24), (120, .lit g.D)]) (c := (P, 24 * (g.D + 1))) (bs := []) (bd := []) ⟨rfl, rfl, rfl, rfl⟩ hrs hr hp hpc hx hf hm ⟨base_at (i := 1) hrs rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (.inr ⟨hpb, hnot⟩)
      (fun w hw p hp b n hb q hq ↦ ?_) hs ⟨fun st1 G1 _ _ ↦ ?_, fun st1 G1 _ _ ↦ ?_, fun st1 G1 _ _ ↦ ?_, fun st1 G1 hs1 hlv1 ↦ ?_, trivial⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl | rfl) | rfl
      · cases hp
      · cases hp
      · cases hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> (rw [hrs] at hb; cases hb; exact hq)
    · exact absurd (mark sm2 G1.conds.1) (by decide)
    · exact absurd (mark sm4 G1.conds.1) (by decide)
    · have : (!(CmpOp.eq.apply .W64 (BitVec.ofNat 64 (g.bufs u).sixteens.2) (BitVec.ofNat 64 18446744073709551615))) = false := G1.conds.1
      rw [mark sm4 rfl] at this
      cases this
    obtain ⟨Q1, sm⟩ := hlv1 rfl
    obtain ⟨-, f1, q1, r1, -, z1⟩ := G1.live rfl
    have sm : ∀ q, ¬ scratchRet m0 S q → ¬ InRange P (24 * (g.D + 1)) q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ sm q h1 fun _ ↦ h2
    have hv0' := src hv0 (fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ hx)) sm
    have hv2' := src hv2 (fun x hx ↦ List.mem_append_left _ hx) sm
    have hs' := lev_same (D := g.D) (lv := fun _ ↦ noBuf) H Q0.kept hno (wr := [(1, 0, 24), (1, 48, 72)]) [0, 2] (by rw [hrs]; rfl) (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [⟨0, .head _, rfl⟩, ⟨2, .tail _ (.head _), rfl⟩]) q1
    let lv1 := Function.update (fun _ : Nat ↦ noBuf) 0 (bufOf (g.bufs u).values)
    let xs1 := Function.update (fun _ : Nat ↦ ([] : List E)) 0 (g.leaves u).values
    have hl1 : Lev g.D st1.data.dmem P (Function.update lv1 2 (bufOf (g.bufs u).fours)) (Function.update xs1 2 (g.leaves u).fours) :=
      hl.change hlv.2.2.2.2.2 (J := [0, 2]) (fun j hj ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
        (fun i hi ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
          exact ⟨(Function.update_of_ne hi.2 _ _).trans (Function.update_of_ne hi.1 _ _), (Function.update_of_ne hi.2 _ _).trans (Function.update_of_ne hi.1 _ _)⟩)
        (fun j hj ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl
          · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), show lv1 0 = bufOf (g.bufs u).values from Function.update_self _ _ _, show xs1 0 = (g.leaves u).values from Function.update_self _ _ _]
            exact ⟨vec_at (v := 20) (by rw [hrs]; rfl) z1 (fun _ h ↦ List.mem_append_left _ h) hv0' rfl rfl rfl, hv0'.val⟩
          · rw [Function.update_self, Function.update_self]
            exact ⟨vec_at (v := 23) (by rw [hrs]; rfl) z1 (fun _ h ↦ List.mem_append_right _ h) hv2' rfl rfl rfl, hv2'.val⟩) hs' hap
    have has1 : Has g u (fun j ↦ j % 2 = 0 ∧ j ≤ lowOf g.D) (Function.update lv1 2 (bufOf (g.bufs u).fours)) (Function.update xs1 2 (g.leaves u).fours) :=
      (none.set (p' := fun j ↦ j = 0) (b := bufOf (g.bufs u).values) lay0 fun i _ ↦ by simp).set (b := bufOf (g.bufs u).fours) (L0.2.2.1 (by omega)) fun i _ ↦ by rw [hlow]; omega
    refine from566 X u (G1.stop _ rfl) (Q1.perm ?_) hl1 has1 (src hv4 (fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) sm) F.w464 w120
      (f1.word rfl (by decide) F.w48) (f1.word rfl (by decide) F.w56) r1.1 (by rw [hlow]; exact r1.2.1) r1.2.2.1 r1.2.2.2.1 hs1 cont
    have p1 : (lvOwn g.D P lv1).Perm ((bufOf (g.bufs u).values).block 24 ++ lvOwn g.D P fun _ ↦ noBuf) := lvOwn_set (D := g.D) (P := P) (lv := fun _ ↦ noBuf) (j := 0) (by omega) rfl (bufOf (g.bufs u).values)
    have p2 := lvOwn_set (D := g.D) (P := P) (lv := lv1) (j := 2) (by omega) (Function.update_of_ne (by decide) _ _) (bufOf (g.bufs u).fours)
    rw [List.perm_iff_count] at p1 p2 ⊢
    intro x
    have e1 := p1 x
    have e2 := p2 x
    simp only [List.count_append] at e1 e2 ⊢
    omega

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.to_top
