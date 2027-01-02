module

public import ProverAsm.Bus.X64.Products.Round.Vert.Cuts
public import ProverAsm.Bus.X64.Products.Round.Vert.Kit
public import ProverAsm.Bus.X64.Products.Kit.Heap
public import ProverAsm.Bus.X64.Products.Kit.Stops
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Build.Start
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Heavy

/-!
# The vertical fold: room for the folded groups

`room_tree`: for the tree `t` (6325, 7241, 7298) the spare buffer has room for `n t` groups at the next tree's start: it had, or it is freed and a new one allocated. A refused allocation is the one stop.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build
open ProverAsm.Bus.X64.Products.Two (allOf_intro)

set_option Elab.async false

@[expose] public section

/-- **The registers at the start of the tree `t`**: the numbers of the folded groups, and the new buffers of the trees before it. -/
structure Nums (m : MachineData) (n : Nat → Nat) (dst : Nat → BitVec 64) (t : Nat) : Prop where
  r14 : reg m .r14 = BitVec.ofNat 64 (n 0)
  r13 : reg m .r13 = BitVec.ofNat 64 (n 1)
  rbx : reg m .rbx = BitVec.ofNat 64 (n 2)
  rsi : reg m .rsi = BitVec.ofNat 64 9223372036854775808
  dst : ∀ u < t, reg m (dstReg u) = dst u

/-- A buffer with room for `n` groups, at a multiple of 64. -/
def Roomy (b : Buf) (n : Nat) : Prop := n ≤ b.cap ∧ 1536 * b.cap < 2 ^ 63 ∧ b.ptr ≠ 0 ∧ b.ptr.toNat % 64 = 0

end

public section

/-- The ghosts of the templates, from 18 on. -/
@[expose] def gh (a : BitVec 64) (n : Nat → Nat) (dst : Nat → BitVec 64) (xs : List (BitVec 64)) : List (BitVec 64) :=
  [a, 0, BitVec.ofNat 64 (n 0), BitVec.ofNat 64 (n 1), BitVec.ofNat 64 (n 2), dst 0, dst 1, dst 2] ++ xs

theorem gh_n {m0 : MachineData} {a : BitVec 64} {n : Nat → Nat} {dst : Nat → BitVec 64} {xs : List (BitVec 64)} : ∀ {u : Nat}, u < 3 → ghosts m0 (gh a n dst xs) (20 + u) = BitVec.ofNat 64 (n u)
  | 0, _ | 1, _ | 2, _ => rfl

theorem gh_d {m0 : MachineData} {a : BitVec 64} {n : Nat → Nat} {dst : Nat → BitVec 64} {xs : List (BitVec 64)} : ∀ {u : Nat}, u < 3 → ghosts m0 (gh a n dst xs) (23 + u) = dst u
  | 0, _ | 1, _ | 2, _ => rfl

theorem zero_eval [Kraken.Labels] {env : Env} {a : Sym} {b : Bool} (h : (zero a).eval env = b) : b = decide (a.eval env = 0) := and_self_zero _ h

theorem size_eval [Kraken.Labels] {env : Env} {t x : Nat} (h : env.vars (20 + t) = BitVec.ofNat 64 x) : (sizeS t).eval env = BitVec.ofNat 64 (1536 * x) := by
  show BinOp.add.apply .W64 (BinOp.shl.apply .W64 (env.vars (20 + t)) (BitVec.ofNat 64 9)) (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (env.vars (20 + t)) (BitVec.ofNat 64 9)) (BitVec.ofNat 64 2)) = _
  rw [h, Round.shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 9 = BitVec.ofNat 64 512 from rfl, ← BitVec.ofNat_mul, Lin.mul_apply, ← BitVec.ofNat_mul, Lin.add_apply, ← BitVec.ofNat_add]
  congr 1
  omega

/-- A saved address is one of a tree before. -/
theorem sav_lt : ∀ t < 3, (∀ p ∈ savR t, p.2 < t ∧ dstReg p.2 = p.1 ∧ calleeSaved p.1 = true) ∧ (∀ p ∈ savA t, p.2 < t ∧ clear [(672, 680), (1808 + 104 * t + 48, 1808 + 104 * t + 72)] p.1 = true ∧ p.1 + 8 ≤ 3072) ∧
    (∀ p ∈ savW t, p.2 < t ∧ p.1 + 8 ≤ 3072) := by decide

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold : List (BitVec 64 × Nat)} {d0 : DataMem} {n : Nat → Nat} {dst : Nat → BitVec 64} {t : Nat}

local notation "Hold'" => Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- **What the work on the tree `t` gives the next.** -/
@[expose] def RoomEnd (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (k : Nat) (s0 st : MachineState) (lines : Nat → BitVec 64 × Nat)
    (Q : MachineState → Prop) (own hold : List (BitVec 64 × Nat)) (d0 : DataMem) (n : Nat → Nat) (dst : Nat → BitVec 64) (t : Nat) : Prop :=
  ∀ st' σ'' (q : Buf), st'.pc = Host.addrOf (k + roomI (t + 1)) → Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 wrV hold d0 lines (depth m0) (q.block 1536 ++ own) σ'' st'.data → Roomy q (n t) →
    Nums st'.data n (fun u ↦ if u = t then q.ptr else dst u) (t + 1) → FW m0 st'.data (1808 + 104 * t + 48) q.cap → FW m0 st'.data (1808 + 104 * t + 56) q.ptr.toNat → FW m0 st'.data (1808 + 104 * t + 64) (n t) →
    (t = 0 → FW m0 st'.data 1416 (n 0) ∧ FW m0 st'.data 1424 (n 1) ∧ FW m0 st'.data 1432 (n 2)) → FrSame m0 (wrB t) st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) Q st'

/-- The registers of the next tree's start. -/
theorem nums_next {A : Cut2} {m1 : MachineData} {m2 : MachineData} {a v : BitVec 64} {xs : List (BitVec 64)} (ht : t < 3) {s : Sym} (hs : s.eval (A.envAt k (ghosts m0 (gh a n dst xs)) m1) = v)
    (h : AllOf (fun p : Reg64 × Sym ↦ reg m2 p.1 = p.2.eval (A.envAt k (ghosts m0 (gh a n dst xs)) m1)) ((.rsi, .lit 9223372036854775808) :: (dstReg t, s) :: (keepB ++ dstR t))) :
    Nums m2 n (fun u ↦ if u = t then v else dst u) (t + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h4, h5, h6, h1, fun u hu ↦ ?_⟩
  by_cases e : u = t
  · rw [ite_eq_left e, e]; exact h2.trans hs
  · rw [ite_eq_right e]
    exact (mem_of_allOf h7 (List.mem_map.mpr ⟨u, List.mem_range.mpr (by omega), rfl⟩)).trans (gh_d (by omega))

set_option maxHeartbeats 2000000 in
/-- **From the free to the next tree.** -/
theorem freed_tree (H : Home') (hp : Placed productsCode k) (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (ht : t < 3) (hn : ∀ u < 3, 0 < n u ∧ n u < 2 ^ 52) {st1 : MachineState} (P : Hold' hold d0 lines (depth m0) own σ' st1.data)
    (hpc : st1.pc = Host.addrOf (k + freedI t)) (r14 : reg st1.data .r14 = BitVec.ofNat 64 (n 0)) (r13 : reg st1.data .r13 = BitVec.ofNat 64 (n 1)) (rbx : reg st1.data .rbx = BitVec.ofNat 64 (n 2)) (sr : ∀ p ∈ savR t, reg st1.data p.1 = dst p.2)
    (sw : ∀ p ∈ savW t, FW m0 st1.data p.1 (dst p.2).toNat) (n3 : t = 0 → FW m0 st1.data 1416 (n 0) ∧ FW m0 st1.data 1424 (n 1) ∧ FW m0 st1.data 1432 (n 2)) (hf : FrSame m0 (wrB t) st.data.dmem st1.data.dmem) (hs : Reaches s0 st1)
    (stop : ∀ st', ProductsRefused k s0 st' → Q st') (cont : RoomEnd rt S σ T pool wp tb cell sc g m0 k s0 st lines Q own hold d0 n dst t) : Eventually (step1 Host.exe) Q st1 := by
  obtain ⟨n1, n2⟩ := hn t ht
  obtain ⟨-, s2, -⟩ := sav_lt t ht
  have hsym : "posix_memalign" ∈ runtimeSyms := by decide
  let vs := gh (gotAddr "posix_memalign") n dst []
  have hrs : (freed t).regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "posix_memalign", 8)] := rfl
  have vz := size_eval (env := (freed t).envAt k (ghosts m0 vs) st1.data) (t := t) (gh_n ht)
  have b1 : ((freed t).envAt k (ghosts m0 vs) st1.data).base 1 = gotAddr "posix_memalign" := base_at (i := 0) hrs rfl
  refine P.walk H hp (freed_ok t ht) (bs := []) (bd := []) (fs := (savW t).map fun p ↦ (p.1, .var (23 + p.2))) (ms := [⟨1, 0, 8, .label "posix_memalign"⟩]) ⟨rfl, by rw [List.map_map]; rfl, rfl, rfl⟩ hrs
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsym) (List.pairwise_singleton _ _) hpc ⟨r14, r13, rbx, allOf_intro fun p hp' ↦ ?_⟩ (allOf_intro fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨b1, trivial⟩ trivial
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st2 G _ _ ↦ ?_, fun st2 G _ _ ↦ ?_, fun st2 G hs2 hlv ↦ ?_, trivial⟩
  · obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hp'
    exact (sr p hq).trans (gh_d (by have := ((sav_lt t ht).1 p hq).1; omega)).symm
  · obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hp'
    show FW m0 st1.data p.1 (ghosts m0 vs (23 + p.2)).toNat
    rw [gh_d (by have := ((sav_lt t ht).2.2 p hq).1; omega)]
    exact sw p hq
  · rw [List.mem_singleton.mp hw, b1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label P.kept hsym
  · simp only [wFreed, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hp'
  · -- The size does not overflow.
    exfalso
    have h : (!CmpOp.ult.apply .W64 (ghosts m0 vs (20 + t)) (BitVec.ofNat 64 6004799503160661) && !CmpOp.eq.apply .W64 (ghosts m0 vs (20 + t)) (BitVec.ofNat 64 6004799503160661)) = true := G.conds.1
    rw [gh_n ht, cmp_ult (by omega) (by decide) rfl, decide_eq_true (by omega)] at h
    exact absurd h (by simp)
  · exfalso
    have h := of_decide_eq_true (zero_eval G.conds.1).symm
    rw [vz] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  obtain ⟨P2, -⟩ := hlv rfl
  obtain ⟨-, f2, -, r2, w2, -⟩ := G.live rfl
  obtain ⟨g1, g2⟩ := G.stop _ rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := r2
  have w0 := w2.2.1
  have wa : ∀ p ∈ savA t, FW m0 st2.data p.1 (dst p.2).toNat := fun p hp' ↦ by
    have := mem_of_allOf w2.2.2 (List.mem_map.mpr ⟨p, hp', rfl⟩)
    have e : (Sym.var (23 + p.2)).eval ((freed t).envAt k (ghosts m0 vs) st1.data) = dst p.2 := gh_d (by have := (s2 p hp').1; omega)
    rwa [e] at this
  have hinF : within [(672, 680)] (wrF t) = true ∧ within (wrF t) (wrF t) = true ∧ within (wrF t) (wrB t) = true :=
    (by decide : ∀ t < 3, within [(672, 680)] (wrF t) = true ∧ within (wrF t) (wrF t) = true ∧ within (wrF t) (wrB t) = true) t ht
  have out : ∀ {L1 : List (Nat × Nat)} {st3 : MachineState}, (L1 = [] ∨ L1 = [(672, 680)]) → FrSame m0 L1 st2.data.dmem st3.data.dmem → FrSame m0 (wrF t) st1.data.dmem st3.data.dmem ∧ (∀ p ∈ savA t, FW m0 st3.data p.1 (dst p.2).toNat) ∧
      FW m0 st3.data (1808 + 104 * t + 48) 0 := fun {L1 st3} hL f3 ↦ by
    have c : ∀ t < 3, clear [(672, 680)] (1808 + 104 * t + 48) = true ∧ ∀ p ∈ savA t, clear [(672, 680)] p.1 = true := by decide
    have f3' : FrSame m0 [(672, 680)] st2.data.dmem st3.data.dmem := by rcases hL with rfl | rfl; exacts [f3.mono (by decide), f3]
    exact ⟨f2.into f3' hinF.1, fun p hp' ↦ f3'.word ((c t ht).2 p hp') (s2 p hp').2.2 (wa p hp'), f3'.word (c t ht).1 (by omega) w0⟩
  -- After `posix_memalign`.
  have given : ∀ (st3 : MachineState) (σ3 : RtState) (q0 : BitVec 64) (own' : List (BitVec 64 × Nat)) (L1 : List (Nat × Nat)), Hold' hold d0 lines (depth m0) own' σ3 st3.data → FW m0 st3.data 672 q0.toNat → (L1 = [] ∨ L1 = [(672, 680)]) →
      After m0 (Kit.written g m0) s0 st2 "posix_memalign" L1 own st3 → ((reg st3.data .rax).setWidth 32 ≠ 0 ∨ q0 = 0 → ∀ st', Reaches st3 st' → (Host.refuses → RefusedExit st') → Eventually (step1 Host.exe) Q st') →
      ((reg st3.data .rax).setWidth 32 = 0 → own' = (q0, 1536 * n t) :: own ∧ q0 ≠ 0 ∧ q0.toNat % 64 = 0) → Eventually (step1 Host.exe) Q st3 := fun st3 σ3 q0 own' L1 P3 hq hL A bad good ↦ by
    obtain ⟨f3, wa3, z3⟩ := out hL A.frame
    let vs3 := gh 0 n dst [0, 0, reg st3.data .rax, q0]
    have hrs3 : (given t).regions (ghosts m0 vs3) = frameReg m0 :: [] := rfl
    have t32 : ∀ {b : Bool}, errC.eval ((given t).envAt k (ghosts m0 vs3) st3.data) = b → b = decide ((reg st3.data .rax).setWidth 32 ≠ 0) := fun {b} h ↦ by
      rw [← h]
      show (!(BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (reg st3.data .rax) &&& BitVec.setWidth 32 (reg st3.data .rax))) == 0#32)) = _
      rw [BitVec.and_self, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, decide_not]
      rfl
    have exit : ∀ {st4 : MachineState} {w : Want}, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ3 lines own' (given t) (ghosts m0 vs3) k st3.data w st4 → w.dead = false →
        w.stop = some (.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 8897) → (Reg64.rdi, Sym.lit 64) ∈ w.regs → Host.refuses → RefusedExit st4 := fun G hd h1 h2 hr ↦ .inl ⟨(G.stop _ h1).1, by
      obtain ⟨-, -, -, r1, -⟩ := G.live hd
      rw [mem_of_allOf r1 h2]
      show BitVec.ofNat 64 64 ≠ 0
      decide, hr⟩
    refine P3.walk H hp (given_ok t ht) (bs := []) (bd := []) (fs := (672, .var 29) :: (1808 + 104 * t + 48, .lit 0) :: (savA t).map fun p ↦ (p.1, .var (23 + p.2))) (ms := []) ⟨rfl, by rw [List.append_nil, List.map_cons, List.map_cons, List.map_map]; rfl, rfl, rfl⟩ hrs3
      (fun _ h ↦ by cases h) .nil (A.pc.trans g2) ⟨rfl, (A.regs .r14 rfl).trans a5, (A.regs .r13 rfl).trans a6, (A.regs .rbx rfl).trans a7, trivial⟩ ⟨hq, z3, allOf_intro fun p hp' ↦ ?_⟩ (fun _ h ↦ by cases h) trivial trivial
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) (Reaches.refl st3) ⟨fun st4 G4 s4 _ ↦ ?_, fun st4 G4 s4 _ ↦ ?_, fun st4 G4 s4 hlv4 ↦ ?_, trivial⟩
    · obtain ⟨p, hq', rfl⟩ := List.mem_map.mp hp'
      show FW m0 st3.data p.1 (ghosts m0 vs3 (23 + p.2)).toNat
      rw [gh_d (by have := (s2 p hq').1; omega)]
      exact wa3 p hq'
    · simp only [wGiven, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> cases hp'
    · exact bad (.inl (of_decide_eq_true (t32 G4.conds.1).symm)) st4 s4 (exit G4 rfl rfl (.head _))
    · exact bad (.inr (of_decide_eq_true (zero_eval G4.conds.1).symm)) st4 s4 (exit G4 rfl rfl (.head _))
    have e0 : (reg st3.data .rax).setWidth 32 = 0 := by simpa using of_decide_eq_false (t32 G4.conds.2.1).symm
    obtain ⟨rfl, q1, q2⟩ := good e0
    obtain ⟨P4, -⟩ := hlv4 rfl
    obtain ⟨-, f4, -, r4, w4, -⟩ := G4.live rfl
    have wn : ∀ {o : Nat}, WordAt st4.data.dmem (gf m0 o) 8 ((Sym.var (20 + t)).eval ((given t).envAt k (ghosts m0 vs3) st3.data)).toNat → FW m0 st4.data o (n t) := fun h ↦ by
      have e : (Sym.var (20 + t)).eval ((given t).envAt k (ghosts m0 vs3) st3.data) = BitVec.ofNat 64 (n t) := gh_n ht
      rwa [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    have hb : (Buf.mk q0 (n t)).block 1536 = [(q0, 1536 * n t)] := by rw [Buf.block, ite_eq_right (by simp only; omega)]
    have c1 : FrSame m0 (wrF t) st1.data.dmem st4.data.dmem := f3.into f4 hinF.2.1
    refine cont st4 σ3 ⟨q0, n t⟩ (G4.stop _ rfl) (by rw [hb]; exact P4) ⟨Nat.le_refl _, by simp only; omega, q1, q2⟩ (nums_next ht rfl r4) (wn w4.1) w4.2.1 (wn w4.2.2.1) (fun h0 ↦ ?_) (hf.into c1 hinF.2.2) (A.reach.trans s4)
    subst h0
    exact ⟨c1.word rfl (by decide) (n3 rfl).1, c1.word rfl (by decide) (n3 rfl).2.1, c1.word rfl (by decide) (n3 rfl).2.2⟩
  refine P2.memalign H hpm hSr g1 (o := 672) (i := 6) (n := 1536 * n t) (a1.trans (frame_ptr H hrs 672)) (by decide) (by rw [a2]; rfl) (by decide) (by rw [a3, vz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega) (by decide) hs2
    (fun st3 σ3 hx href P3 A ↦ ?_) fun st3 σ3 q0 hx hq wq P3 A ↦ ?_
  · refine given st3 σ3 0 own [] P3 (A.frame.word rfl (by decide) w2.1) (.inl rfl) A (fun _ st4 s4 he ↦ ?_) fun h ↦ absurd h hx
    have := A.answered (fun v ↦ v.setWidth 32 ≠ 0) hx st4 s4
    rw [g2] at this
    exact .done _ (stop _ (lib_stop (i := givenI t - 1) (l := "posix_memalign@GOTPCREL") (f := "posix_memalign") ((by decide +kernel : ∀ t < 3, (calls.any fun c ↦ c == (givenI t - 1, some "posix_memalign@GOTPCREL")) = true) t ht) rfl
      (by rwa [show givenI t - 1 + 1 = givenI t from (by decide : ∀ t < 3, givenI t - 1 + 1 = givenI t) t ht]) (he href)))
  · have hq0 : q0 ≠ 0 := (own_live P3.kept (b := (q0, 1536 * n t)) List.mem_cons_self).2.2.1
    exact given st3 σ3 q0 _ _ P3 wq (.inr rfl) A (fun h ↦ (h.elim (absurd hx) (absurd · hq0))) fun _ ↦ ⟨rfl, hq0, hq⟩

set_option maxHeartbeats 1000000 in
/-- **The spare buffer of the tree `t` gets room** for the tree's folded groups. -/
theorem room_tree (H : Home') (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (ht : t < 3) (hn : ∀ u < 3, 0 < n u ∧ n u < 2 ^ 52) {b : Buf}
    (P : Hold' hold d0 lines (depth m0) (b.block 1536 ++ own) σ' st.data) (hpc : st.pc = Host.addrOf (k + roomI t)) (N : Nums st.data n dst t) (hh : ∀ x ∈ b.block 1536, x ∉ hold) (hb : 1536 * b.cap < 2 ^ 63 ∧ b.ptr ≠ 0 ∧ b.ptr.toNat % 64 = 0)
    (w1 : FW m0 st.data (1808 + 104 * t + 48) b.cap) (w2 : FW m0 st.data (1808 + 104 * t + 56) b.ptr.toNat) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : RoomEnd rt S σ T pool wp tb cell sc g m0 k s0 st lines Q own hold d0 n dst t) : Eventually (step1 Host.exe) Q st := by
  obtain ⟨n1, n2⟩ := hn t ht
  have hsym : "free" ∈ runtimeSyms := by decide
  let vs := gh (gotAddr "free") n dst [BitVec.ofNat 64 b.cap, b.ptr]
  have hrs : (room t).regions (ghosts m0 vs) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  have b1 : ((room t).envAt k (ghosts m0 vs) st.data).base 1 = gotAddr "free" := base_at (i := 0) hrs rfl
  have vl : ∀ {c : Bool}, (lessC t).eval ((room t).envAt k (ghosts m0 vs) st.data) = c → c = decide (n t ≤ b.cap) := fun {c} h ↦ by
    have h : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 b.cap) (ghosts m0 vs (20 + t))) = c := h
    rw [gh_n ht, cmp_ult (by omega) (by omega) rfl, ← decide_not] at h
    rw [← h]
    exact decide_eq_decide.mpr (by omega)
  have hinB : within (wrB t) (wrB t) = true := (by decide : ∀ t < 3, within (wrB t) (wrB t) = true) t ht
  have nums : ∀ {m1 : MachineData} {l : List (Nat × Sym)}, AllOf (fun x : Nat × Sym ↦ WordAt m1.dmem (gf m0 x.1) 8 (x.2.eval ((room t).envAt k (ghosts m0 vs) st.data)).toNat) (numW t ++ l) → t = 0 →
      FW m0 m1 1416 (n 0) ∧ FW m0 m1 1424 (n 1) ∧ FW m0 m1 1432 (n 2) := fun {m1 l} h h0 ↦ by
    subst h0
    obtain ⟨h1, h2, h3, -⟩ := h
    have key : ∀ {o u : Nat}, u < 3 → WordAt m1.dmem (gf m0 o) 8 (ghosts m0 vs (20 + u)).toNat → FW m0 m1 o (n u) := fun {o u} hu h ↦ by
      rwa [gh_n hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (hn u hu).2; omega)] at h
    exact ⟨key (u := 0) (by decide) h1, key (u := 1) (by decide) h2, key (u := 2) (by decide) h3⟩
  refine P.walk H hp (room_ok t ht) (bs := []) (bd := []) (fs := [(1808 + 104 * t + 48, .var 26), (1808 + 104 * t + 56, .var 27)]) (ms := [⟨1, 0, 8, .label "free"⟩]) ⟨rfl, rfl, rfl, rfl⟩ hrs
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsym) (List.pairwise_singleton _ _) hpc ⟨N.rsi, N.r14, N.r13, N.rbx, allOf_intro fun p hp' ↦ ?_⟩
    ⟨by show FW m0 _ _ (BitVec.ofNat 64 b.cap).toNat; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], w2, trivial⟩ (fun w hw ↦ ?_) ⟨b1, trivial⟩ trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl)
    (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp'
    have hu := List.mem_range.mp hu
    exact (N.dst u hu).trans (gh_d (by omega)).symm
  · rw [List.mem_singleton.mp hw, b1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label P.kept hsym
  · simp only [wRoom, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hp'
  · -- The buffer is large enough.
    obtain ⟨P1, -⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, wd, -⟩ := G.live rfl
    have hle := of_decide_eq_true (vl G.conds.1).symm
    have c : ∀ t < 3, clear (wrL t) (1808 + 104 * t + 48) = true := by decide
    have hin : within (wrL t) (wrB t) = true := (by decide : ∀ t < 3, within (wrL t) (wrB t) = true) t ht
    have c' : ∀ t < 3, clear (wrL t) (1808 + 104 * t + 56) = true := by decide
    have e : (Sym.var (20 + t)).eval ((room t).envAt k (ghosts m0 vs) st.data) = BitVec.ofNat 64 (n t) := gh_n ht
    have w64 : WordAt st1.data.dmem (gf m0 (1808 + 104 * t + 64)) 8 ((Sym.var (20 + t)).eval ((room t).envAt k (ghosts m0 vs) st.data)).toNat := wd.1
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at w64
    exact cont st1 σ' b (G.stop _ rfl) P1 ⟨hle, hb⟩ (nums_next ht rfl r1) (f1.word (c t ht) (by omega) w1) (f1.word (c' t ht) (by omega) w2) w64 (nums (l := []) (by rw [List.append_nil]; exact wd.2)) (FrSame.into (fun _ _ _ ↦ rfl) f1 hin) hs1
  all_goals
    obtain ⟨P1, -⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, wd, -⟩ := G.live rfl
    have hc := zero_eval G.conds.1
  · have h0 : b.cap = 0 := by
      have := congrArg BitVec.toNat (of_decide_eq_true hc.symm)
      change (BitVec.ofNat 64 b.cap).toNat = 0 at this
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have hbl : b.block 1536 = [] := by rw [Buf.block, ite_eq_left h0]
    rw [hbl] at P1
    obtain ⟨-, a1, a2, a3, a4⟩ := r1
    refine freed_tree H hp hpm hSr ht hn P1 (G.stop _ rfl) a1 a2 a3 (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (nums wd) (hf := f1) hs1 stop cont
    · exact (mem_of_allOf a4 (List.mem_map.mpr ⟨p, hp', rfl⟩)).trans (gh_d (by have := ((sav_lt t ht).1 p hp').1; omega))
    · have := mem_of_allOf wd (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp', rfl⟩))
      have e : (Sym.var (23 + p.2)).eval ((room t).envAt k (ghosts m0 vs) st.data) = dst p.2 := gh_d (by have := ((sav_lt t ht).2.2 p hp').1; omega)
      rwa [e] at this
  · have h0 : b.cap ≠ 0 := fun h0 ↦ of_decide_eq_false hc.symm (by show BitVec.ofNat 64 b.cap = 0; rw [h0]; rfl)
    have hbl : b.block 1536 = [(b.ptr, 1536 * b.cap)] := by rw [Buf.block, ite_eq_right h0]
    rw [hbl] at P1 hh
    obtain ⟨g1, g2⟩ := G.stop _ rfl
    obtain ⟨a0, -, a1, a2, a3, a4⟩ := r1
    refine P1.free H hfree hSr (hh _ List.mem_cons_self) g1 a0 hs1 fun st2 σ2 P2 A ↦ ?_
    have kw : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st2.data o v := fun ho h ↦ A.frame.word rfl ho h
    refine freed_tree H hp hpm hSr ht hn P2 (A.pc.trans g2) ((A.regs .r14 rfl).trans a1) ((A.regs .r13 rfl).trans a2) ((A.regs .rbx rfl).trans a3) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_)
      (fun h0 ↦ let ⟨x, y, z⟩ := nums wd h0; ⟨kw (by decide) x, kw (by decide) y, kw (by decide) z⟩) (f1.into A.frame (by unfold within; rfl)) A.reach stop cont
    · obtain ⟨s1, -, s3⟩ := (sav_lt t ht).1 p hp'
      exact (A.regs p.1 s3).trans ((mem_of_allOf a4 (List.mem_map.mpr ⟨p, hp', rfl⟩)).trans (gh_d (by omega)))
    · obtain ⟨s1, s2⟩ := (sav_lt t ht).2.2 p hp'
      have := mem_of_allOf wd (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp', rfl⟩))
      have e : (Sym.var (23 + p.2)).eval ((room t).envAt k (ghosts m0 vs) st.data) = dst p.2 := gh_d (by omega)
      rw [e] at this
      exact kw s2 this

end

end

#guard_axioms room_tree

end ProverAsm.Bus.X64.Products.Vert
