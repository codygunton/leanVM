module

public import ProverAsm.Bus.X64.Table.Prove.Msg.AccState
public import ProverAsm.Bus.X64.Table.Prove.Msg.Env
import all ProverAsm.Bus.X64.Table.Prove.Msg.AccWalks
import ProverAsm.Bus.X64.Table.Prove.Msg.AccChecks
import ProverAsm.Bus.X64.Table.Prove.Msg.ExpandSite
import ProverAsm.Bus.X64.Table.Prove.Msg.Job
import ProverAsm.Bus.X64.Table.Jobs.Share
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Heavy

/-!
# A table's first active round: the workers' slots are added up and freed (2351 to 2595)

- `SumAt`: the head of the loop, the first slots added. `acc_start`, `acc_turn`, `acc_loop`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverX64V3Clmul.KeccakGkr.RowsSums (den)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open ProverAsm.Bus.X64.Table.Prove.Evals (ncols)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The first `w` slots are added up, and their scratches freed**; `d0` is the memory after the job. -/
structure SumAt [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v s : BitVec 64) (d0 : DataMem) (w : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  buf : Buf c r i g q rs v ((s, slotBytes * c.T) :: heldFrom (jobX c r i g q rs v s P d) d0 w) σ' lines P d sp bytes pv m
  same : ∀ x, Made (jobX c r i g q rs v s P d) x → m.dmem.get? x = d0.get? x
  done : ∃ cs, SlotsDone (jobX c r i g q rs v s P d) (tasksN c r) cs d0
  sums : AccAt c (sumW (jobX c r i g q rs v s P d) d0 w) m
  words : FW c m 1248 c.T ∧ FW c m 520 s.toNat ∧ FW c m 528 v.toNat
  r15 : reg m .r15 = off s (slotBytes * w + 8)
  r13 : reg m .r13 = off s (slotBytes * c.T)
  rbx : reg m .rbx = recOf P i

/-- The frame's ranges that the loop writes. -/
def accL : List (Nat × Nat) := ((locM ++ locS).map (·.2) ++ stO).map fun o ↦ (o, o + 32)

end

section
variable [Host] {c : TCall} {k r i w Sr : Nat} {g q v s : BitVec 64} {rs : List (BitVec 64)} {d0 : DataMem} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}

omit [Host] in
theorem gh_word (c : TCall) (a b x y z : BitVec 64) (f : Nat → BitVec 64) {n : Nat} (hn : n < 144) : gh c ([a, b, x, y, z] ++ (List.range 144).map f) (24 + n) = f n := by
  show ghosts c.m0 _ _ = _
  unfold ghosts
  rw [ite_eq_right (by omega), show 24 + n - 18 = n + 6 by omega]
  show (((List.range 144).map f)).getD n 0 = f n
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn]
  rfl

omit [Host] in
theorem frees : ((callsIn tableCode 0 tableCode.length).contains (2578, some "free@GOTPCREL")) = true := by set_option maxRecDepth 100000 in decide +kernel

omit [Host] in
theorem accL_ok : (entClear accL && clearAll accL bufOs && clearAll accL [1248, 520, 528]) = true := by decide +kernel

omit [Host] in
/-- What a slot holds: nothing, or a scratch and the sums. -/
theorem slot_kind {y : ExpandJob} {cs : List Claim} {n : Nat} (h : SlotsDone y n cs d0) (hw : w < y.T) (h1 : 0 < y.n) (h2 : y.n < 2 ^ 52) :
    (wordOf d0 (y.slot w) 8 = 2 ^ 64 - 1 ∧ ProverAsm.Runtime.WordAt d0 (y.slot w) 8 (2 ^ 64 - 1) ∧ y.K.H w d0 = [] ∧ ∀ j, slotW y d0 w j = 0) ∨
      ∃ p : BitVec 64, ProverAsm.Runtime.WordAt d0 (y.slot w) 8 (32 * y.n) ∧ ProverAsm.Runtime.WordAt d0 (off (y.slot w) 8) 8 p.toNat ∧ y.K.H w d0 = [(p, 2048 * y.n)] ∧
        ∀ j, slotW y d0 w j = BitVec.ofNat 64 (wordOf d0 (off (y.slot w) (32 + 8 * j)) 8) := by
  rcases h.slot w hw with ⟨-, hz⟩ | ⟨-, ⟨p, a1, a2, -, -⟩, -⟩
  · exact .inl ⟨hz.2, hz, ite_eq_left hz.2, fun j ↦ ite_eq_left hz.2⟩
  · have hne : wordOf d0 (y.slot w) 8 ≠ 2 ^ 64 - 1 := by rw [a1.2]; omega
    exact .inr ⟨p, a1, a2, (ite_eq_right hne).trans (by rw [a2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]), fun j ↦ ite_eq_right hne⟩

omit [Host] in
/-- The loop's test: the next slot is the end. -/
theorem turn_end {s : BitVec 64} {w T : Nat} (hs : s.toNat + 1280 * T ≤ 2 ^ 64) (h0 : 0 < s.toNat) (hw : w < T) : CmpOp.eq.apply .W64 (off s (1280 * w) + BitVec.ofInt 64 1280) (off s (1280 * T)) = decide (w + 1 = T) := by
  generalize hm : 1280 * w = a
  generalize hn : 1280 * T = b at hs
  have ha : a + 1280 ≤ b := by omega
  have e : off s a + BitVec.ofInt 64 1280 = s + BitVec.ofNat 64 (a + 1280) := by
    rw [show BitVec.ofInt 64 1280 = BitVec.ofNat 64 1280 by decide, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, eq64, decide_eq_decide]
  constructor
  · intro hx
    have hx := congrArg BitVec.toNat ((BitVec.add_right_inj s).mp hx)
    rw [ofNat_word (by omega), ofNat_word (by omega)] at hx
    omega
  · intro hx
    have : a + 1280 = b := by omega
    rw [this, off]

/-- **A turn.** -/
theorem acc_turn (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) (hw : w < c.T) {s0 st : MachineState} (hpc : st.pc = Host.addrOf (k + 2483))
    (h : SumAt c r i g q rs v s d0 w σ' lines P d sp bytes pv st.data) (hal : s.toNat % 128 = 0) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st' σ'', Reaches s0 st' → SumAt c r i g q rs v s d0 (w + 1) σ'' lines P d sp bytes pv st'.data → (st'.pc = Host.addrOf (k + 2483) ∧ w + 1 < c.T ∨ st'.pc = Host.addrOf (k + 2595) ∧ w + 1 = c.T) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H : HomeC c := he.home (by omega)
  have eB : LocalArea.bytes = 3840 := rfl
  have h0 := h.buf.ent.act.turn
  have hk := h0.keptC H
  let y := jobX c r i g q rs v s P d
  let f := sumW y d0 w
  obtain ⟨cs, hcs⟩ := h.done
  obtain ⟨n0, n1, -, -⟩ := Evals.Entry.inp_sizes he h0.lt
  have hsb : (s, slotBytes * c.T) ∈ ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 w) P d pv := ownE_more (.tail _ (.head _))
  have hsn := own_seen H hk hsb
  have hsw : s.toNat + 1280 * c.T ≤ 2 ^ 64 := hsn.noWrap
  have e1 : (off s (1280 * w)).toNat = s.toNat + 1280 * w := toNat_add_ofNat _ _ (by omega)
  have hsl : Seen c.S c.m0 st.data.dmem (off s (1280 * w), 1280) := hsn.part (by show 1280 * w + 1280 ≤ 1280 * c.T; omega) (by decide)
  have hsm : "free" ∈ runtimeSyms := by decide +kernel
  have smd : ∀ o n, o + n ≤ 1184 → Same d0 st.data.dmem (off (off s (1280 * w)) o) n := fun o n ho ↦ Same.of_range fun x hx ↦
    h.same x (made_slot (y := y) hsw hw (inRange_sub ho (by decide) hx))
  -- The slot's first two words, whatever it holds.
  let z0 := BitVec.ofNat 64 (wordOf st.data.dmem (off s (1280 * w)) 8)
  let z1 := BitVec.ofNat 64 (wordOf st.data.dmem (off (off s (1280 * w)) 8) 8)
  have rdw : ∀ o, o + 8 ≤ 1280 → ProverAsm.Runtime.WordAt st.data.dmem (off (off s (1280 * w)) o) 8 (wordOf st.data.dmem (off (off s (1280 * w)) o) 8) := fun o ho ↦
    ⟨fun j hj ↦ (hsl.part (o := o) (k := 8) ho (by decide)).map j hj, rfl⟩
  let vs : List (BitVec 64) := [off s (1280 * w), gotAddr "free", off s (slotBytes * c.T), z0, z1] ++ (List.range 144).map f
  have hrs : sumT.regions (gh c vs) = frameReg c.m0 :: [(off s (1280 * w), 1280), (gotAddr "free", 8)] := rfl
  have hv : ∀ p ∈ locR, ∀ t < 4, 4 * p.1 + t < 144 := by decide
  have hvM : ∀ p ∈ locM, ∀ t < 4, 4 * p.1 + t < 144 := by decide
  have tab : ∀ p ∈ sumE, p.1.eval (sumT.envAt k (gh c vs) st.data) = den (fun j ↦ if j < 144 then f j else BitVec.ofNat 64 (wordOf st.data.dmem (off (off s (1280 * w)) (32 + 8 * (j - 144))) 8)) p.2 := fun p hp ↦ by
    obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
    have hj := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [den_names, ite_eq_left hj]
      exact gh_word c _ _ _ _ _ f hj
    · rw [den_names, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact ProverX64V3Clmul.Mle.EqEval.load_eq_wordOf' _ _ _ _
  have hkind := slot_kind hcs hw n0 n1
  have hz0 : z0 = BitVec.ofNat 64 (wordOf d0 (y.slot w) 8) := by
    have hx : wordOf st.data.dmem (off s (1280 * w)) 8 = wordOf d0 (y.slot w) 8 := wordOf_congr fun j hj ↦ by
      have := smd 0 8 (by decide) j hj
      rw [show off (off s (1280 * w)) 0 = y.slot w from BitVec.add_zero _] at this
      exact this
    show BitVec.ofNat 64 _ = _
    rw [hx]
  have f8 : ∀ n : Nat, off (off s (1280 * w)) (1280 + n) = off s (slotBytes * (w + 1) + n) := fun n ↦ by rw [off_off, show 1280 * w + (1280 + n) = slotBytes * (w + 1) + n by unfold slotBytes; omega]
  -- The end of a turn.
  have hp0 : 0 < s.toNat := Nat.pos_of_ne_zero fun h0 ↦ (own_live hk hsb).2.2.1 (BitVec.eq_of_toNat_eq h0)
  have last : ∀ {b : Bool}, CmpOp.eq.apply .W64 (off s (1280 * w) + BitVec.ofInt 64 1280) (off s (1280 * c.T)) = b → (b = true ∧ w + 1 = c.T ∨ b = false ∧ w + 1 < c.T) := fun {b} hb ↦ by
    rw [turn_end hsw hp0 hw] at hb
    by_cases hc : w + 1 = c.T
    · exact .inl ⟨by rw [← hb]; exact decide_eq_true hc, hc⟩
    · exact .inr ⟨by rw [← hb]; exact decide_eq_false hc, by omega⟩
  have e15 : reg st.data .r15 = off s (1280 * w) + BitVec.ofInt 64 8 := by
    rw [h.r15, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, show slotBytes * w + 8 = 1280 * w + 8 from rfl]
    exact (off_off s (1280 * w) 8).symm
  have e13 : reg st.data .r13 = off s (slotBytes * c.T) := h.r13
  have sep : SepRo sumT.ro 1 [(off s (1280 * w), 1280), (gotAddr "free", 8)] := ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩
  have seen : AllOf (Seen c.S c.m0 st.data.dmem) [(off s (1280 * w), 1280), (gotAddr "free", 8)] := ⟨hsl, got_seen H hk hsm, trivial⟩
  refine table_walk_of (st := st) H hk h0.body.rbp hp wSumX hrs seen sep hpc rfl ⟨e15, e13, trivial⟩ (allOf_mk fun p hp ↦ ?_) ⟨rfl, trivial⟩ trivial (fun p hp ↦ ?_) (fun p hp ↦ ?_) ⟨trivial, trivial, trivial, rfl, trivial⟩ hr
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, ⟨8, accL, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩,
      ⟨0, accL, depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, trivial⟩
  · rw [show sumT.words = [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨2, 0, 8, .label "free"⟩] ++ locM.flatMap fun p ↦ (List.range 4).map fun t ↦ fw (p.2 + 8 * t) (.var (24 + 4 * p.1 + t)) from rfl] at hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · have := ByteWord.ofNat (rdw 0 (by decide))
        rw [show off (off s (1280 * w)) 0 = off s (1280 * w) from BitVec.add_zero _] at this
        show ByteWord _ (off s (1280 * w) + BitVec.ofNat 64 0) 8 z0
        rw [BitVec.add_zero]
        exact this
      · exact .ofNat (rdw 8 (by decide))
      · show ByteWord _ (gotAddr "free" + BitVec.ofNat 64 0) 8 _
        rw [BitVec.add_zero]
        exact got_label hk hsm
    · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have ht := List.mem_range.mp ht
      refine frame_in H hrs (.of (h.sums.mem u hu t ht) ?_)
      have e : gh c vs (24 + 4 * u.1 + t) = f (4 * u.1 + t) := (congrArg (gh c vs) (Nat.add_assoc 24 (4 * u.1) t)).trans (gh_word c _ _ _ _ _ f (hvM u hu t ht))
      exact congrArg BitVec.toNat e
  · rw [show sumT.vregs = locR.map fun p ↦ (p.2, (List.range 4).map fun t ↦ .var (24 + 4 * p.1 + t)) from rfl] at hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    intro j hj
    have hj : 64 * j < 512 := hj
    rw [h.sums.regs u hu j (by omega)]
    by_cases hj4 : j < 4
    · rw [ite_eq_left hj4]
      have e : vlaneAt ((List.range 4).map fun t ↦ Sym.var (24 + 4 * u.1 + t)) j = .var (24 + (4 * u.1 + j)) := by
        unfold vlaneAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj4, ← Nat.add_assoc]
        rfl
      rw [e]
      exact (gh_word c _ _ _ _ _ f (hv u hu j hj4)).symm
    · rw [ite_eq_right hj4]
      have e : vlaneAt ((List.range 4).map fun t ↦ Sym.var (24 + 4 * u.1 + t)) j = .lit 0 := by
        unfold vlaneAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)]
        rfl
      rw [e]
      rfl
  · rw [show sumT.bounds = frameBounds sumB ++ (List.range 36).map fun g ↦ alignFactAt 1 (32 + 32 * g) 32 from rfl] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact frame_bounds H hrs (bs := sumB) (by decide +kernel) p hp
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
      have hu := List.mem_range.mp hu
      refine ProverAsm.Bus.X64.LayoutOf.Fn.align_ok (e := 5) (b := off s (1280 * w)) rfl (by decide) ?_
      have : (off (off s (1280 * w)) (32 + 32 * u)).toNat = s.toNat + 1280 * w + (32 + 32 * u) := by rw [← e1]; exact toNat_add_ofNat _ _ (by omega)
      rw [this]
      omega
  -- No sums in the slot.
  iterate 2
    have ce : CmpOp.eq.apply .W64 z0 (BitVec.ofNat 64 18446744073709551615) = true := hl.2.1.2.1
    rw [eq64, decide_eq_true_eq] at ce
    have hN : wordOf d0 (y.slot w) 8 = 2 ^ 64 - 1 := by
      have := congrArg BitVec.toNat (hz0.symm.trans ce)
      rwa [ofNat_word (wordOf_lt_pow _ _ 8)] at this
    have hnone := hkind.resolve_right fun ⟨p, a1, _⟩ ↦ by
      have hN : 32 * ncols c i = 2 ^ 64 - 1 := a1.2.symm.trans hN
      omega
    have hf : sumW y d0 (w + 1) = f := funext fun j ↦ by show f j ^^^ slotW y d0 w j = f j; rw [hnone.2.2.2 j]; simp
    have hh : heldFrom y d0 w = heldFrom y d0 (w + 1) := by rw [heldFrom_succ hw, hnone.2.2.1]; rfl
    have hac : AccAt c f st1.data := by
      have h1 := acc_leaf H hl.1 tab none_ok rfl
      refine ⟨fun p hp j hj ↦ (h1.regs p hp j hj).trans ?_, fun p hp t ht ↦ ?_⟩
      · by_cases hj4 : j < 4
        · rw [ite_eq_left hj4, ite_eq_left hj4, den_names, ite_eq_left (hv p hp j hj4)]
        · rw [ite_eq_right hj4, ite_eq_right hj4]
      · have := h1.mem p hp t ht
        rwa [den_names, ite_eq_left (hvM p hp t ht)] at this
    have rg := fun {q : Reg64} {v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
    have hs : SumAt c r i g q rs v s d0 (w + 1) σ' lines P d sp bytes pv st1.data :=
      { buf := by
          have := h.buf.stay he H s1 k1 (fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ ((List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ hb) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ ((List.mem_append.mp hb).resolve_right List.not_mem_nil)))) (List.mem_append_right _))
            (rg (v := .reg .r14) (by decide +kernel)) (rg (v := .reg .r12) (by decide +kernel))
          rwa [show heldFrom (jobX c r i g q rs v s P d) d0 w = _ from hh] at this
        same := fun x hx ↦ by
          obtain ⟨b, hb, hin, -⟩ : ∃ b ∈ ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 w) P d pv, InRange b.1 b.2 x ∧ True := by
            rcases hx with hx | hx
            · exact ⟨_, hsb, hx, trivial⟩
            · exact ⟨(v, 384 * sideOf c r i d), ownE_more (.head _), by have hx : InRange v (192 * (2 * sideOf c r i d)) x := hx; rwa [← Nat.mul_assoc] at hx, trivial⟩
          exact (s1.blocks b hb x hin).trans (h.same x hx)
        done := h.done
        sums := by rw [show sumW (jobX c r i g q rs v s P d) d0 (w + 1) = f from hf]; exact hac
        words := ⟨s1.word (os := [1248]) (by decide) (by decide) h.words.1, s1.word (os := [520]) (by decide) (by decide) h.words.2.1, s1.word (os := [528]) (by decide) (by decide) h.words.2.2⟩
        r15 := (rg (v := .ptr 1 1288) (by decide +kernel)).trans (f8 8)
        r13 := rg (v := .var 21) (by decide +kernel)
        rbx := (rg (v := .reg .rbx) (by decide +kernel)).trans h.rbx }
    rcases last hl.2.1.1 with ⟨hb, hT⟩ | ⟨hb, hT⟩
    · first
        | exact absurd hb Bool.false_ne_true
        | exact cont st1 σ' r1 hs (.inr ⟨hl.2.2, hT⟩)
    · first
        | exact absurd hb.symm Bool.false_ne_true
        | exact cont st1 σ' r1 hs (.inl ⟨hl.2.2, hT⟩)
  -- A slot with sums has a scratch.
  · have ce : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 z0 z0) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [zero64, decide_eq_true_eq] at ce
    have hN := congrArg BitVec.toNat (hz0.symm.trans ce)
    rw [ofNat_word (wordOf_lt_pow _ _ 8)] at hN
    have hN : wordOf d0 (y.slot w) 8 = 0 := hN
    rcases hkind with ⟨hx, -⟩ | ⟨p, a1, -⟩
    · exact absurd (hN.symm.trans hx) (by decide)
    · have hN : 32 * ncols c i = 0 := a1.2.symm.trans hN
      omega
  have ce : CmpOp.eq.apply .W64 z0 (BitVec.ofNat 64 18446744073709551615) = false := hl.2.1.2.1
  rw [eq64, decide_eq_false_iff_not] at ce
  obtain ⟨p, a1, a2, a3, a4⟩ := hkind.resolve_left fun hx ↦ ce (by rw [hz0, hx.1]; rfl)
  have rg := fun {q : Reg64} {v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
  have hz1 : z1 = p := by
    have : wordOf st.data.dmem (off (off s (1280 * w)) 8) 8 = p.toNat := (wordOf_congr (smd 8 8 (by decide))).trans a2.2
    show BitVec.ofNat 64 _ = p
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpm : (ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 w) P d pv).Perm ((p, 2048 * y.n) :: ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 (w + 1)) P d pv) := by
    rw [heldFrom_succ hw, a3]
    exact ownE_hs.trans (List.perm_middle.trans (.cons _ ownE_hs.symm))
  have hnp := List.nodup_cons.mp (hpm.nodup_iff.mp (own_nodup hk))
  have hsub : ∀ x ∈ ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 (w + 1)) P d pv, x ∈ (ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 w) P d pv).filter (· ∉ [(p, 2048 * y.n)]) := fun x hx ↦
    List.mem_filter.mpr ⟨hpm.mem_iff.mpr (.tail _ hx), by simpa using fun e : x = (p, 2048 * y.n) ↦ hnp.1 (e ▸ hx)⟩
  have hsv := mem_leaf H hl.1 tab saved_ok rfl
  have hsl' := mem_leaf H hl.1 tab slot_ok rfl
  refine free_step H hfree hSr k1 (hpm.mem_iff.mpr (.head _)) hl.2.2.1 ((rg (v := .var 23) (by decide +kernel)).trans hz1) r1 fun st2 σ2 hk2 a5 ↦ ?_
  have k2 := hk2.sub hsub hnp.2
  have s2 : Stay c [] (ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 (w + 1)) P d pv) st1.data st2.data := (Stay.after a5).sub hsub
  have s1' := s1.sub (bs' := ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 (w + 1)) P d pv) fun x hx ↦ (List.mem_filter.mp (hsub x hx)).1
  have hsb' : (s, slotBytes * c.T) ∈ ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 (w + 1)) P d pv := ownE_more (.tail _ (.head _))
  let vs2 : List (BitVec 64) := [off s (1280 * w), 0, off s (slotBytes * c.T)]
  have hrs2 : freedT.regions (gh c vs2) = frameReg c.m0 :: [(off s (1280 * w), 1280)] := rfl
  have hsl2 : Seen c.S c.m0 st2.data.dmem (off s (1280 * w), 1280) := (own_seen H k2 hsb').part (by show 1280 * w + 1280 ≤ 1280 * c.T; omega) (by decide)
  refine table_walk (st := st2) H k2 ((s1.rbp.trans h0.body.rbp) ▸ s2.rbp) hp wFreedX hrs2 ⟨hsl2, trivial⟩ ⟨trivial, trivial⟩ (a5.pc.trans hl.2.2.2) rfl
    ⟨(a5.regs .r15 rfl).trans (rg (v := .ptr 1 8) (by decide +kernel)), (a5.regs .r13 rfl).trans (rg (v := .var 21) (by decide +kernel)), trivial⟩ trivial trivial trivial (fun _ hx ↦ by cases hx) (bs := sumB) rfl (by decide +kernel) ⟨trivial, trivial, trivial⟩ a5.reach
    ⟨⟨8, accL, depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨8, accL, depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
  all_goals
    have rg3 := fun {q : Reg64} {v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl3 hx
    have vM : ∀ p ∈ locM ++ locS, ∀ t < 4, 4 * p.1 + t < 144 ∧ clearAll [] [p.2 + 8 * t] = true := by decide +kernel
    have vN : ∀ p ∈ locN, ∀ t < 4, 4 * p.1 + t < 144 ∧ clearAll [] [p.2 + 8 * t] = true := by decide +kernel
    have ld : ∀ {o : Nat} {x : BitVec 64}, FW c st2.data o x.toNat → (Sym.load 0 (o + 8) 8).eval (freedT.envAt k (gh c vs2) st2.data) = x := fun {o x} hx ↦ by
      refine (ProverX64V3Clmul.Mle.EqEval.load_eq_wordOf' _ _ _ _).trans ?_
      show BitVec.ofNat 64 (wordOf st2.data.dmem ((frameReg c.m0).1 + BitVec.ofNat 64 (o + 8)) 8) = x
      rw [show (frameReg c.m0).1 + BitVec.ofNat 64 (o + 8) = gf c.m0 o from H.slot _, show wordOf st2.data.dmem (gf c.m0 o) 8 = x.toNat from hx.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have tab3 : ∀ p ∈ freedE, p.1.eval (freedT.envAt k (gh c vs2) st2.data) = den (fun j ↦ if j < 144 then f j else slotW y d0 w (j - 144)) p.2 := fun p hp ↦ by
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨u, hu, hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
        have ht := List.mem_range.mp ht
        obtain ⟨w1, w2⟩ := vM u hu t ht
        have hx := hsv u hu t ht
        beta_reduce at hx
        rw [den_names, ite_eq_left w1] at hx
        rw [den_names, ite_eq_left w1]
        exact ld (s2.word w2 (.head _) hx)
      · obtain ⟨u, hu, hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
        have ht := List.mem_range.mp ht
        obtain ⟨w1, w2⟩ := vN u hu t ht
        have hx := hsl' u hu t ht
        beta_reduce at hx
        rw [den_names, ite_eq_right (by omega), Nat.add_sub_cancel_left, wordOf_congr (smd (32 + 8 * (4 * u.1 + t)) 8 (by omega)), show off (off s (1280 * w)) _ = off (y.slot w) _ from rfl, ← a4] at hx
        rw [den_names, ite_eq_right (by omega), Nat.add_sub_cancel_left]
        exact ld (s2.word w2 (.head _) hx)
    have hac : AccAt c (sumW y d0 (w + 1)) st3.data := by
      have h1 := acc_leaf H hl3.1 tab3 freed_ok rfl
      have e : ∀ n, n < 144 → den (fun j ↦ if j < 144 then f j else slotW y d0 w (j - 144)) (names [n, 144 + n]) = sumW y d0 (w + 1) n := fun n hn ↦ by
        rw [den_names2, ite_eq_left hn, ite_eq_right (by omega), Nat.add_sub_cancel_left]
        rfl
      refine ⟨fun p hp j hj ↦ (h1.regs p hp j hj).trans ?_, fun p hp t ht ↦ ?_⟩
      · by_cases hj4 : j < 4
        · rw [ite_eq_left hj4, ite_eq_left hj4, e _ (hv p hp j hj4)]
        · rw [ite_eq_right hj4, ite_eq_right hj4]
      · have := h1.mem p hp t ht
        rwa [e _ (hvM p hp t ht)] at this
    have s13 := s1'.trans (s2.trans s3 fun _ h ↦ h) fun _ h ↦ h
    have cr : ∀ r, calleeSaved r = true → wFreedX.S0.reg r = some (.reg r) → wSumX.S2.reg r = some (.reg r) → reg st3.data r = reg st.data r := fun r hc h1 h2 ↦ (rg3 h1).trans ((a5.regs r hc).trans (rg h2))
    have hs : SumAt c r i g q rs v s d0 (w + 1) σ2 lines P d sp bytes pv st3.data :=
      { buf := h.buf.stay he H s13 k3 (fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ ((List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ hb) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ ((List.mem_append.mp hb).resolve_right List.not_mem_nil)))) (List.mem_append_right _))
          (cr .r14 rfl (by decide +kernel) (by decide +kernel)) (cr .r12 rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)
        same := fun x hx ↦ by
          obtain ⟨b, hb, hin, -⟩ : ∃ b ∈ ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldFrom y d0 (w + 1)) P d pv, InRange b.1 b.2 x ∧ True := by
            rcases hx with hx | hx
            · exact ⟨_, hsb', hx, trivial⟩
            · exact ⟨(v, 384 * sideOf c r i d), ownE_more (.head _), by have hx : InRange v (192 * (2 * sideOf c r i d)) x := hx; rwa [← Nat.mul_assoc] at hx, trivial⟩
          exact (s13.blocks b hb x hin).trans (h.same x hx)
        done := h.done
        sums := hac
        words := ⟨s13.word (os := [1248]) (by decide +kernel) (by decide) h.words.1, s13.word (os := [520]) (by decide +kernel) (by decide) h.words.2.1, s13.word (os := [528]) (by decide +kernel) (by decide) h.words.2.2⟩
        r15 := (rg3 (v := .ptr 1 1288) (by decide +kernel)).trans (f8 8)
        r13 := rg3 (v := .var 21) (by decide +kernel)
        rbx := (cr .rbx rfl (by decide +kernel) (by decide +kernel)).trans h.rbx }
    rcases last hl3.2.1.1 with ⟨hb, hT⟩ | ⟨hb, hT⟩
    · first
        | exact absurd hb Bool.false_ne_true
        | exact cont st3 σ2 r3 hs (.inr ⟨hl3.2.2, hT⟩)
    · first
        | exact absurd hb.symm Bool.false_ne_true
        | exact cont st3 σ2 r3 hs (.inl ⟨hl3.2.2, hT⟩)

/-- **The loop.** -/
theorem acc_loop (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) (hal : s.toNat % 128 = 0) {s0 : MachineState} : ∀ (n w : Nat) (σ' : RtState) (st : MachineState), c.T = w + n + 1 →
    st.pc = Host.addrOf (k + 2483) → SumAt c r i g q rs v s d0 w σ' lines P d sp bytes pv st.data → Reaches s0 st →
      Eventually (step1 Host.exe) (At k 2595 fun m ↦ ∃ σ'', SumAt c r i g q rs v s d0 c.T σ'' lines P d sp bytes pv m) st
  | n, w, σ', st, hn, hpc, h, hr => acc_turn he hp hfree hSr (by omega) hpc h hal hr fun st' σ'' hr' h' hx ↦ by
    rcases hx with ⟨hx, hT⟩ | ⟨hx, hT⟩
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact acc_loop he hp hfree hSr hal n' (w + 1) σ'' st' (by omega) hx h' hr'
    · exact .done _ ⟨hx, σ'', hT ▸ h'⟩

/-- **The slots are added up** (2351 to 2595): `IN_TASK` is cleared, each slot is added to the sums, and its scratch is freed. -/
public theorem acc_all (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 2351 (Swept c r i g q rs v s σ' lines P d sp bytes pv) (At k 2595 fun m ↦ ∃ d0 σ'', SumAt c r i g q rs v s d0 c.T σ'' lines P d sp bytes pv m) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have h0 := h.buf.ent.act.turn
  have hk := h0.keptC H
  obtain ⟨hT0, hT⟩ := threads_few hk
  let d0 := (clr (itOf c) m).dmem
  let own := ownE c i g q rs ((v, 384 * sideOf c r i d) :: (s, slotBytes * c.T) :: heldBy (jobX c r i g q rs v s P d) d0) P d pv
  have hsb : (s, slotBytes * c.T) ∈ own := ownE_more (.tail _ (.head _))
  let vs : List (BitVec 64) := [itOf c, 0, s, BitVec.ofNat 64 c.T, BitVec.ofNat 64 (slotBytes * c.T)]
  have hrs : clearT.regions (gh c vs) = frameReg c.m0 :: [(itOf c, 1)] := rfl
  have w := fun {o v : Nat} (ho : o < 3833) (hw : FW c (clr (itOf c) m) o v) ↦ (frame_busy H ho).mp hw
  refine busy_walk 1 (st := ⟨m, _⟩) H hk h.some h0.body.rbp hp wClearX hrs ⟨task_seen H h.some, trivial⟩ ⟨trivial, trivial⟩ (fun r hr ↦ (Option.some.inj (hr.symm.trans (by rw [hrs]; rfl)))) rfl rfl ⟨h.regs.r15, h.regs.r13, trivial⟩
    ⟨frame_in H hrs (.of (w (by decide) h0.words2.inTask) ?_), frame_in H hrs (.ofNat (w (by decide) h.words.2.2.2.1)), trivial⟩ trivial trivial (fun _ h ↦ by cases h)
    (fun p hp ↦ frame_bounds H hrs (bs := sumB) (by decide +kernel) p hp) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ ?_⟩, ⟨8, (520, 528) :: accL, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ ?_⟩, trivial⟩
  · show (itOf c + BitVec.ofInt 64 0).toNat = _
    rw [add_ofInt_zero]
  · have e : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 c.T)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [zero64, decide_eq_true_eq] at e
    have := congrArg BitVec.toNat e
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ c.T = 0; omega)
  have rg := fun {q : Reg64} {v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
  have hz := busy_zero hl (j := 1) (by rw [hrs]; rfl) (by decide +kernel)
  have ceq : ∀ q, st1.data.dmem.get? q = (clr (itOf c) st1.data).dmem.get? q := fun q ↦ by
    by_cases e : q = itOf c
    · rw [e, clr_self, hz]
    · rw [clr_off e]
  have s12 : Stay c ((520, 528) :: accL) own (clr (itOf c) m) st1.data := s1.trans (stay_eq (bs := own) rfl ceq : Stay c [] own (clr (itOf c) st1.data) st1.data) fun _ h ↦ h
  have hac := acc_leaf H hl.1 (e := []) (b := fun _ ↦ 0) (fun _ hx ↦ by cases hx) clear_ok rfl
  refine (acc_loop he hp hfree hSr h.align (d0 := d0) (c.T - 1) 0 σ' st1 (by omega) hl.2.2 ?_ r1).mono fun st' ⟨hpc, σ'', hh⟩ ↦ .inl ⟨hpc, d0, σ'', hh⟩
  exact
    { buf := by
        rw [heldFrom_zero]
        exact h.buf.stay he H s12 (k1.unset H (by omega) hz) (fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ ((List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ hb) fun hb ↦
            List.mem_append_right _ (List.mem_append_left _ ((List.mem_append.mp hb).resolve_right List.not_mem_nil)))) (List.mem_append_right _))
          (rg (v := .reg .r14) (by decide +kernel)) (rg (v := .reg .r12) (by decide +kernel)) (by decide +kernel)
      same := fun x hx ↦ by
        rcases hx with hx | hx
        · exact s12.blocks _ hsb x hx
        · exact s12.blocks (v, 384 * sideOf c r i d) (ownE_more (.head _)) x (by have hx : InRange v (192 * (2 * sideOf c r i d)) x := hx; rwa [← Nat.mul_assoc] at hx)
      done := h.done
      sums := hac
      words := ⟨s12.word (os := [1248]) (by decide +kernel) (by decide) h.words.1, tmpl_word H hrs hl (o := 520) (v := .var 21) (by decide +kernel), s12.word (os := [528]) (by decide +kernel) (by decide) h.words.2.2.2.2⟩
      r15 := (rg (v := .bin .add .W64 (.lit 8) (.var 21)) (by decide +kernel)).trans (by show BinOp.add.apply .W64 (BitVec.ofNat 64 8) s = s + BitVec.ofNat 64 8; rw [add64, BitVec.add_comm])
      r13 := (rg (v := .bin .add .W64 (.var 21) (.var 23)) (by decide +kernel)).trans (add64 _ _)
      rbx := (rg (v := .reg .rbx) (by decide +kernel)).trans h.rbx }

end

#guard_axioms acc_turn
#guard_axioms acc_all

end ProverAsm.Bus.X64.Table.Prove.Msg
