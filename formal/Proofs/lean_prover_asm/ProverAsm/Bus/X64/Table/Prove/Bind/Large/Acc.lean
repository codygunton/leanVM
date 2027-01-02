module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Ran
public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.AccWalks
public import ProverAsm.Bus.X64.Table.Prove.Bind.Sum
public import ProverAsm.Bus.X64.Table.Prove.Busy
import ProverAsm.Bus.X64.Table.Prove.Join
import all ProverAsm.Bus.X64.Table.Prove.Bind.Sum
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.AccWalks
import ProverAsm.Bus.X64.Table.Prove.Bind.FewVals
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Slots
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The fold of a large table: the loop over the slots (4346 to 4451)

- `GroupsAt`: the 24 groups of words in the loop's registers and places. `sumW`: what they are behind `n` slots.
- `cleared`: from the job's end to the loop's head. `add_slots`: the loop.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The groups `f`** in the loop's registers and places: word `t` of group `g` is `f (4 g + t)`. -/
def GroupsAt [LocalArea] (m0 : MachineData) (f : Nat → BitVec 64) (m : MachineData) : Prop :=
  (∀ p ∈ locR, ∀ j < 8, lane64 (m.zmms.get512 p.2) j = four (fun t ↦ f (4 * p.1 + t)) j) ∧ ∀ p ∈ locM, ∀ t < 4, ProverAsm.Runtime.WordAt m.dmem (gf m0 (p.2 + 8 * t)) 8 (f (4 * p.1 + t)).toNat

/-- Word `j` of the slot at `a`, behind its tag's 32 bytes. -/
def slotW (d : DataMem) (a : BitVec 64) (j : Nat) : BitVec 64 := BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 (32 + 8 * j)) 8)

/-- **The sum of the first `n` slots** whose tag is 1, word by word. -/
def sumW (d : DataMem) (q : BitVec 64) : Nat → Nat → BitVec 64
  | 0, _ => 0
  | n + 1, j => if d.get? (off q (slotBytes * n)) = some 1 then sumW d q n j ^^^ slotW d (off q (slotBytes * n)) j else sumW d q n j

/-- The ranges of the frame that the loop writes. -/
def accL : List (Nat × Nat) := [(32, 64), (352, 384), (96, 128), (224, 256), (576, 608), (384, 416), (256, 288), (480, 512), (192, 224)]

/-- **The table's state while the slots are summed.** -/
structure Cleared [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  held : Held c r i (rowsAt c.a r) { weighted c r i d rk with state := some (foldOf c r i d rk X).1 } σ' lines P d rk sp bytes pv m
  kept : KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) m
  many : 4 ≤ varAt c.a r
  active : varAt c.a r < (tabOf c.a r i d).tau
  state : (tabOf c.a r i d).state = some X
  len : FW c m 160 (2 * (2 ^ varAt c.a r / 16) * (tabOf c.a r i d).form.width)
  count : FW c m 1120 c.T
  r12 : reg m .r12 = off P.tables (tableBytes * 6)
  r14 : reg m .r14 = q
  r15 : reg m .r15 = recOf P i

/-- **The loop's state** behind `n` slots, which are those of `e`. -/
structure Adding [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (e : DataMem) (n : Nat) (m : MachineData) : Prop where
  st : Cleared c r i X q σ' lines P d rk sp bytes pv m
  same : ∀ x, InRange q (slotBytes * c.T) x → m.dmem.get? x = e.get? x
  sums : GroupsAt c.m0 (sumW e q n) m

end

public section
variable [Host] {c : TCall} {k r i : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {m m' : MachineData}

omit [Host] in
/-- The ghosts behind the named ones. -/
theorem gh_far {hd : List (BitVec 64)} {f : Nat → BitVec 64} {n j : Nat} (hj : j < n) : gh c (hd ++ (List.range n).map f) (19 + hd.length + j) = f j := by
  show (if 19 + hd.length + j = 17 then _ else (_ :: (hd ++ (List.range n).map f)).getD (19 + hd.length + j - 18) 0) = _
  rw [ite_eq_right (by omega), show 19 + hd.length + j - 18 = hd.length + j + 1 by omega, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

omit [Host] in
/-- **The groups at a leaf** whose check is `groupsOk`. -/
theorem groups_leaf [Kraken.Labels] [LocalArea] {m0 d d1 : MachineData} {A : Cut2} {S : SState} {e : List (Sym × List Term)} {g : Nat → BitVec 64} {ret : BitVec 64} {b : Nat → BitVec 64} {t : Nat → List Term} (hm : Match (A.env g d ret) S d1) (he : ∀ p ∈ e, p.1.eval (A.env g d ret) = den b p.2)
    (h : groupsOk A S e t = true) (hb : (A.regions g)[0]? = some (frameReg m0)) (hs : ∀ o, (frameReg m0).1 + BitVec.ofNat 64 (o + 8) = gf m0 o) : GroupsAt m0 (fun j ↦ den b (t j)) d1 := by
  simp only [groupsOk, Bool.and_eq_true] at h
  refine ⟨fun p hp j hj ↦ ?_, fun p hp j hj ↦ ?_⟩
  · have h1 := List.all_eq_true.mp h.1 p hp
    unfold vecTerms at h1
    split at h1
    · rename_i ls hls
      have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
      split at h2
      · rename_i l hl
        have e1 := hm.vregs p.2 ls hls j (by show 64 * j < 512; omega)
        rw [e1, nfB_sound he hl, eq_of_addT (of_decide_eq_true h2)]
        unfold four
        split <;> rfl
      · cases h2
    · cases h1
  · have h1 := List.all_eq_true.mp (List.all_eq_true.mp h.2 p hp) j (List.mem_range.mpr hj)
    have h2 := leaf_terms hm he h1 hb
    rwa [hs] at h2

omit [Host] in
theorem GroupsAt.congr [LocalArea] {m0 m : MachineData} {f g : Nat → BitVec 64} (h : GroupsAt m0 f m) (e : ∀ j < 96, f j = g j) : GroupsAt m0 g m := by
  refine ⟨fun p hp j hj ↦ (h.1 p hp j hj).trans ?_, fun p hp t ht ↦ ?_⟩
  · have := (by decide : ∀ p ∈ locR, p.1 < 24) p hp
    unfold four
    split
    · exact e _ (by omega)
    · rfl
  · have := (by decide : ∀ p ∈ locM, p.1 < 24) p hp
    have e1 := e (4 * p.1 + t) (by omega)
    rw [← e1]
    exact h.2 p hp t ht

/-- **The state across a step** that writes the loop's places alone. -/
theorem Cleared.stay (he : Entry c) (H : HomeC c) (h : Cleared c r i X q σ' lines P d rk sp bytes pv m) {L : List (Nat × Nat)} (s : Stay c L (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) m m')
    (k1 : KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) m') (h12 : reg m' .r12 = reg m .r12) (h14 : reg m' .r14 = reg m .r14) (h15 : reg m' .r15 = reg m .r15)
    (hL : (heldClear L && clearAll L [160, 1120]) = true := by decide) : Cleared c r i X q σ' lines P d rk sp bytes pv m' := by
  rw [Bool.and_eq_true] at hL
  have k2 := k1.sub (own' := P.blocks c.a.n ++ pv.block 1) (fun _ h ↦ .tail _ h) (List.nodup_cons.mp (own_nodup k1)).2
  exact ⟨h.held.stay he H (s.sub fun _ h ↦ .tail _ h) k2 hL.1, k1, h.many, h.active, h.state, s.word hL.2 (.head _) h.len, s.word hL.2 (.tail _ (.head _)) h.count, h12.trans h.r12, h14.trans h.r14, h15.trans h.r15⟩

omit [Host] in
/-- The test of a slot's tag. -/
theorem tag_cond [Kraken.Labels] {env : Env} {t : Nat} (h : (Sym.var 25).eval env = BitVec.ofNat 64 t) (ht : t = 0 ∨ t = 1) : (SBool.not (.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 25)) (.lit 1))).eval env = decide (¬ t = 1) := by
  show (!CmpOp.eq.apply .W8 ((UnOp.bytes 0 1).apply .W64 ((Sym.var 25).eval env)) (BitVec.ofNat 64 1)) = _
  rw [h]
  rcases ht with rfl | rfl <;> decide

omit [Host] in
/-- A word that the memories agree on. -/
theorem slotW_agree [Kraken.Labels] {d d' : DataMem} {a : BitVec 64} {j : Nat} (hm : ∀ t < 8, (d.get? (a + BitVec.ofNat 64 (32 + 8 * j) + BitVec.ofNat 64 t)).isSome)
    (h : ∀ t < 8, d'.get? (a + BitVec.ofNat 64 (32 + 8 * j) + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 (32 + 8 * j) + BitVec.ofNat 64 t)) : slotW d' a j = slotW d a j := by
  have h1 : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 (32 + 8 * j)) 8 (wordOf d (a + BitVec.ofNat 64 (32 + 8 * j)) 8) := ⟨hm, rfl⟩
  exact congrArg _ (h1.of_agree h).2

/-- **The loop over the slots.** -/
theorem add_slots (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {e : DataMem} (htag : ∀ w < c.T, e.get? (off q (slotBytes * w)) = some 0 ∨ e.get? (off q (slotBytes * w)) = some 1) (hq : q.toNat % 128 = 0) : ∀ f n, n + f = c.T → 0 < f →
    Stretch k 4386 (fun m ↦ Adding c r i X q σ' lines P d rk sp bytes pv e n m ∧ reg m .rcx = BitVec.ofNat 64 (slotBytes * n) ∧ reg m .rax = BitVec.ofNat 64 (slotBytes * c.T))
      (At k 4451 (Adding c r i X q σ' lines P d rk sp bytes pv e c.T))
  | 0, _, _, h0 => absurd h0 (Nat.lt_irrefl _)
  | f + 1, n, hn, _ => by
    rintro m ⟨h, hcx, hax⟩
    have H : HomeC c := he.home hS
    have hk := h.st.kept
    obtain ⟨-, hT⟩ := threads_few hk
    have hw1 := (own_live hk (.head _)).2.1
    unfold NoWrap at hw1
    simp only [slotBytes] at hw1
    let p := off q (slotBytes * n)
    have ep : p.toNat = q.toNat + 896 * n := toNat_add_ofNat _ _ (by simp only [slotBytes]; omega)
    have hsl : Seen c.S c.m0 m.dmem (slotsOf c q) := own_seen H hk (.head _)
    have hseen : Seen c.S c.m0 m.dmem (p, 896) := hsl.part (o := slotBytes * n) (k := 896) (by simp only [slotBytes]; omega) (by decide)
    have inS : ∀ o < 896, InRange q (slotBytes * c.T) (p + BitVec.ofNat 64 o) := fun o ho ↦ by
      rw [show p + BitVec.ofNat 64 o = q + BitVec.ofNat 64 (slotBytes * n + o) from (BitVec.add_assoc _ _ _).trans (congrArg _ (BitVec.ofNat_add _ _).symm)]
      exact inRange_lt' (by simp only [slotBytes]; omega)
    have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
    have htm : m.dmem.get? p = e.get? p := by have := h.same _ (inS 0 (by decide)); rwa [z0] at this
    obtain ⟨t, ht, htv⟩ : ∃ t : Nat, (t = 0 ∨ t = 1) ∧ e.get? p = some (UInt8.ofNat t) := (htag n (by omega)).elim (fun h ↦ ⟨0, .inl rfl, h⟩) fun h ↦ ⟨1, .inr rfl, h⟩
    let F := sumW e q n
    let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), q, BitVec.ofNat 64 (slotBytes * n), BitVec.ofNat 64 (slotBytes * c.T), p, BitVec.ofNat 64 t] ++ (List.range 96).map F
    have hrs : accT.regions (gh c vs) = frameReg c.m0 :: [(p, 896)] := rfl
    have far : ∀ j < 96, gh c vs (26 + j) = F j := fun j hj ↦ gh_far (hd := [_, _, _, _, _, _, _]) hj
    have hwf := tmpl_wf (A := accT) (st := ⟨m, 0⟩) (k := k) (g := gh c vs) H hk hrs (fun r hr ↦ List.mem_singleton.mp hr ▸ hseen) ⟨trivial, trivial⟩
    let b : Nat → BitVec 64 := fun j ↦ if j < 96 then F j else slotW m.dmem p (j - 96)
    have tab : ∀ x ∈ accE, x.1.eval (accT.envAt k (gh c vs) m) = den b x.2 := fun x hx ↦ by
      obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
      have hj := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [den_one]
        exact (far j hj).trans (ite_eq_left hj).symm
      · rw [den_one]
        refine (load_at hwf (r := 1) (n := 896) (a := p) rfl (by omega) (.ofNat ⟨fun t ht ↦ ?_, rfl⟩)).trans ?_
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hseen.map _ (by simp only; omega)
        · show _ = if 96 + j < 96 then _ else slotW m.dmem p (96 + j - 96)
          rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
          rfl
    have hslot : ∀ j < 96, slotW m.dmem p j = slotW e p j := fun j hj ↦ by
      have hx : ∀ t < 8, p + BitVec.ofNat 64 (32 + 8 * j) + BitVec.ofNat 64 t = p + BitVec.ofNat 64 (32 + 8 * j + t) := fun t _ ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine (slotW_agree (fun t ht ↦ ?_) fun t ht ↦ ?_).symm
      · rw [hx t ht]; exact hseen.map _ (by simp only; omega)
      · rw [hx t ht]; exact (h.same _ (inS _ (by omega))).symm
    have fin : ∀ (S : SState) (st1 : MachineState), Match (accT.envAt k (gh c vs) m) S st1.data → (S.reg .r15 = some (.var 19) ∧ S.reg .r12 = some (.var 20) ∧ S.reg .r14 = some (.var 21)) → GroupsAt c.m0 (sumW e q (n + 1)) st1.data →
        KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) st1.data → Stay c accL (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) m st1.data → Adding c r i X q σ' lines P d rk sp bytes pv e (n + 1) st1.data :=
      fun S st1 hM ⟨a1, a2, a3⟩ hg k1 s1 ↦ ⟨h.st.stay he H s1 k1 ((hM.regs _ _ a2).trans h.st.r12.symm) ((hM.regs _ _ a3).trans h.st.r14.symm) ((hM.regs _ _ a1).trans h.st.r15.symm), fun x hx ↦ (s1.blocks _ (.head _) x hx).trans (h.same x hx), hg⟩
    have e2 : BinOp.add.apply .W64 (BitVec.ofNat 64 896) (BitVec.ofNat 64 (slotBytes * n)) = BitVec.ofNat 64 (slotBytes * (n + 1)) := by rw [add64, ← BitVec.ofNat_add]; exact congrArg _ (by unfold slotBytes; omega)
    have key : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (slotBytes * c.T)) (BinOp.add.apply .W64 (BitVec.ofNat 64 896) (BitVec.ofNat 64 (slotBytes * n))) = decide (c.T = n + 1) := by
      rw [e2, eq64]
      refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      have := congrArg BitVec.toNat h
      rw [ofNat_word (by unfold slotBytes; omega), ofNat_word (by unfold slotBytes; omega)] at this
      unfold slotBytes at this
      omega
    have add1 : t = 1 → ∀ (st1 : MachineState), Match (accT.envAt k (gh c vs) m) wAcc.S1 st1.data → GroupsAt c.m0 (sumW e q (n + 1)) st1.data := fun ht1 st1 hM ↦ by
      refine (groups_leaf (m0 := c.m0) (A := accT) hM tab add_terms (by rw [hrs]; rfl) H.slot).congr fun j hj ↦ ?_
      rw [den_two]
      have e1 : e.get? (off q (slotBytes * n)) = some 1 := by rw [ht1] at htv; exact htv
      have e2 : b j = F j := ite_eq_left hj
      have e3 : b (96 + j) = slotW e p j := by
        show (if 96 + j < 96 then _ else slotW m.dmem p (96 + j - 96)) = _
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hslot j hj]
      rw [e2, e3, sumW, ite_eq_left e1]
    have add0 : t = 0 → ∀ (st1 : MachineState), Match (accT.envAt k (gh c vs) m) wAcc.S0 st1.data → GroupsAt c.m0 (sumW e q (n + 1)) st1.data := fun ht0 st1 hM ↦ by
      refine (groups_leaf (m0 := c.m0) (A := accT) hM tab skip_terms (by rw [hrs]; rfl) H.slot).congr fun j hj ↦ ?_
      rw [den_one]
      have e1 : ¬ e.get? (off q (slotBytes * n)) = some 1 := by rw [show e.get? (off q (slotBytes * n)) = some 0 from by rw [ht0] at htv; exact htv]; decide
      have e2 : b j = F j := ite_eq_left hj
      rw [e2, sumW, ite_eq_right e1]
    have tg := tag_cond (env := accT.envAt k (gh c vs) m) (t := t) rfl ht
    have rcx1 : ∀ {S : SState} {st1 : MachineState}, Match (accT.envAt k (gh c vs) m) S st1.data → S.reg .rcx = some (.bin .add .W64 (.lit 896) (.var 22)) → reg st1.data .rcx = BitVec.ofNat 64 (slotBytes * (n + 1)) := fun hM h ↦ (hM.regs _ _ h).trans e2
    have next : ∀ {st1 : MachineState}, Reaches ⟨m, Host.addrOf (k + 4386)⟩ st1 → st1.pc = Host.addrOf (k + 4386) → c.T ≠ n + 1 → Adding c r i X q σ' lines P d rk sp bytes pv e (n + 1) st1.data → reg st1.data .rcx = BitVec.ofNat 64 (slotBytes * (n + 1)) →
        reg st1.data .rax = BitVec.ofNat 64 (slotBytes * c.T) → Eventually (step1 Host.exe) (fun st ↦ At k 4451 (Adding c r i X q σ' lines P d rk sp bytes pv e c.T) st ∨ TableRefused k ⟨m, Host.addrOf (k + 4386)⟩ st) st1 := fun r1 hpc hne hA h1 h2 ↦
      then_at (add_slots he hp hS htag hq f (n + 1) (by omega) (by omega)) r1 ⟨hpc, hA, h1, h2⟩
    have last : c.T = n + 1 → ∀ {st1 : MachineState}, Adding c r i X q σ' lines P d rk sp bytes pv e (n + 1) st1.data → Adding c r i X q σ' lines P d rk sp bytes pv e c.T st1.data := fun h1 _ h2 ↦ h1 ▸ h2
    refine table_walk (A := accT) (st := ⟨m, _⟩) H hk h.st.held.rounds.body.rbp hp wAcc hrs ⟨hseen, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.st.r15, h.st.r12, h.st.r14, hcx, hax, trivial⟩
      (allOf_mk fun w hw ↦ ?_) trivial ⟨?_, trivial⟩ (fun x hx ↦ ?_) (bs := accB) rfl rfl ⟨trivial, trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨8, accL, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, ⟨8, accL, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩,
        ⟨8, accL, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, ⟨8, accL, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, trivial⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · intro u hu
        have hu : u < 1 := hu
        obtain rfl : u = 0 := by omega
        show m.dmem.get? (p + BitVec.ofNat 64 0 + BitVec.ofNat 64 0) = some (Sym.byteOf (BitVec.ofNat 64 t) 0)
        rw [z0, z0, htm, htv]
        rcases ht with rfl | rfl <;> rfl
      · obtain ⟨x, hx, hw⟩ := List.mem_flatMap.mp hw
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
        have ht := List.mem_range.mp ht
        have hx' := (by decide : ∀ p ∈ locM, p.1 < 24) x hx
        refine frame_in H hrs (.of (h.sums.2 x hx t ht) (congrArg BitVec.toNat (?_ : gh c vs (26 + 4 * x.1 + t) = _)))
        rw [show 26 + 4 * x.1 + t = 26 + (4 * x.1 + t) by omega]
        exact far _ (by omega)
    · show BinOp.add.apply .W64 q (BitVec.ofNat 64 (slotBytes * n)) = p + BitVec.ofInt 64 0
      rw [add64, add_ofInt_zero]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hy' := (by decide : ∀ p ∈ locR, p.1 < 24) y hy
      refine vec_four (n := 26 + 4 * y.1) (h.sums.1 y hy) fun t ht ↦ ?_
      show gh c vs (26 + 4 * y.1 + t) = _
      rw [show 26 + 4 * y.1 + t = 26 + (4 * y.1 + t) by omega]
      exact far _ (by omega)
    all_goals
      have ec := hl.2.1.1
      have et := hl.2.1.2.1
      change (CmpOp.eq.apply .W64 (BitVec.ofNat 64 (slotBytes * c.T)) (BinOp.add.apply .W64 (BitVec.ofNat 64 896) (BitVec.ofNat 64 (slotBytes * n)))) = _ at ec
      rw [key] at ec
      have et := tg.symm.trans et
    · exact .done _ (.inl ⟨hl.2.2, last (of_decide_eq_true ec) (fin _ st1 hl.1 (by decide +kernel) (add0 (ht.resolve_right (of_decide_eq_true et)) st1 hl.1) k1 s1)⟩)
    · exact next r1 hl.2.2 (of_decide_eq_false ec) (fin _ st1 hl.1 (by decide +kernel) (add0 (ht.resolve_right (of_decide_eq_true et)) st1 hl.1) k1 s1) (rcx1 hl.1 (by decide +kernel)) (hl.1.regs .rax (.var 23) (by decide +kernel))
    · exact .done _ (.inl ⟨hl.2.2, last (of_decide_eq_true ec) (fin _ st1 hl.1 (by decide +kernel) (add1 (Classical.not_not.mp (of_decide_eq_false et)) st1 hl.1) k1 s1)⟩)
    · exact next r1 hl.2.2 (of_decide_eq_false ec) (fin _ st1 hl.1 (by decide +kernel) (add1 (Classical.not_not.mp (of_decide_eq_false et)) st1 hl.1) k1 s1) (rcx1 hl.1 (by decide +kernel)) (hl.1.regs .rax (.var 23) (by decide +kernel))

/-- **From the job's end to the loop**: `IN_TASK` is cleared, every group is zero. -/
theorem cleared (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 4346 (FoldRan c r i X v q σ' lines P d rk sp bytes pv) (At k 4386 fun m ↦ ∃ e, SlotSums c r (jobF c r i X v q P d rk) e ∧ Adding c r i X q σ' lines P d rk sp bytes pv e 0 m ∧ reg m .rcx = BitVec.ofNat 64 0 ∧
      reg m .rax = BitVec.ofNat 64 (slotBytes * c.T) ∧ q.toNat % 128 = 0) := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.kept
  obtain ⟨hT0, hT⟩ := threads_few hk
  obtain ⟨pf, ef, e1, e2, e3⟩ := h.two
  have fw : ∀ {o n : Nat}, o < 3833 → FW c (clr (itOf c) m) o n → FW c m o n := fun ho h ↦ (frame_busy H ho).mp h
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), 0, q, BitVec.ofNat 64 c.T, BitVec.ofNat 64 pf, BitVec.ofNat 64 ef, itOf c]
  have hrs : clearT.regions (gh c vs) = frameReg c.m0 :: [(itOf c, 1)] := rfl
  refine busy_walk (A := clearT) 1 (st := ⟨m, _⟩) H hk h.some h.held.rounds.body.rbp hp wClear hrs ⟨task_seen H h.some, trivial⟩ ⟨trivial, trivial⟩ (fun r hr ↦ (Option.some.inj (hr.symm.trans (by rw [hrs]; rfl)))) rfl rfl
    ⟨h.r15, h.r12, h.r14, trivial⟩ ⟨frame_in H hrs (.of (fw (by decide) h.held.rounds.words2.inTask) ?_), frame_in H hrs (.ofNat (fw (by decide) h.count.1)), frame_in H hrs (.ofNat (fw (by decide) e2)), frame_in H hrs (.ofNat (fw (by decide) e3)), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (frame_bounds H hrs (bs := accB) (by decide)) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ ?_⟩, ⟨8, accL, depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ ?_⟩, trivial⟩
  · show (itOf c + BitVec.ofInt 64 0).toNat = _
    rw [add_ofInt_zero]
  · have ec := hl.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 0) = true at ec
    rw [eq64] at ec
    have := congrArg BitVec.toNat (of_decide_eq_true ec)
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ c.T = 0; omega)
  have hz := busy_zero hl (j := 1) (by rw [hrs]; rfl) (by decide +kernel)
  have ceq : ∀ q, st1.data.dmem.get? q = (clr (itOf c) st1.data).dmem.get? q := fun q ↦ by
    by_cases e : q = itOf c
    · rw [e, clr_self, hz]
    · rw [clr_off e]
  have k2 := k1.unset H (by omega) hz
  have s2 : Stay c [] (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) (clr (itOf c) st1.data) st1.data := stay_eq rfl ceq
  have s := s1.trans s2 fun _ h ↦ h
  have C : Cleared c r i X q σ' lines P d rk sp bytes pv (clr (itOf c) m) := ⟨h.held, hk, h.many, h.active, h.state, h.len, h.count.2, h.r12, h.r14, h.r15⟩
  refine .done _ (.inl ⟨hl.2.2, _, h.slots, ⟨C.stay he H s k2 ((hl.1.regs .r12 (.var 20) (by decide +kernel)).trans h.r12.symm) ((hl.1.regs .r14 (.var 22) (by decide +kernel)).trans h.r14.symm) ((hl.1.regs .r15 (.var 19) (by decide +kernel)).trans h.r15.symm), fun x hx ↦ s.blocks _ (.head _) x hx, ?_⟩,
    hl.1.regs .rcx (.lit 0) (by decide +kernel), ?_, h.align⟩)
  · exact (groups_leaf (m0 := c.m0) (A := clearT) (b := fun _ ↦ 0) hl.1 (fun _ h ↦ absurd h List.not_mem_nil) clear_zero (by rw [hrs]; rfl) H.slot).congr fun j _ ↦ rfl
  · refine (hl.1.regs .rax (.bin .add .W64 (.bin .mul .W64 (.var 25) (.lit 896)) (.bin .mul .W64 (.var 24) (.lit 896))) (by decide +kernel)).trans ?_
    show BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 ef) (BitVec.ofNat 64 896)) (BinOp.mul.apply .W64 (BitVec.ofNat 64 pf) (BitVec.ofNat 64 896)) = _
    rw [add64, mul64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    exact congrArg _ (by simp only [slotBytes]; omega)

end

#guard_axioms add_slots
#guard_axioms groups_leaf
#guard_axioms cleared
#guard_axioms Cleared.stay

end ProverAsm.Bus.X64.Table.Prove.Bind
