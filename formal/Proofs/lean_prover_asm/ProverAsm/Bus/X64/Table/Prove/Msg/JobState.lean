module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Grps
public import ProverAsm.Bus.X64.Table.Jobs.Expand
public import ProverAsm.Model.Table.Kernel
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A table's first active round, eight rows a half or more: the states while the job is set up (1667 to 1795)

- `WordsIn`: words of the frame, in a list. `words_in`: from a leaf.
- `StateBuf`: the state's buffer is there. `JobSet`: so are the job's words.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

open ProverAsm.Bus.X64.Table (SplatsAt)

set_option Elab.async false

@[expose] public section

/-- The blocks of eight rows in a half. -/
abbrev blocksOf (c : TCall) (r : Nat) : Nat := 2 ^ varAt c.a r / 8

/-- The state's columns. -/
abbrev widthOf (i : Nat) (d : Driver) : Nat := (tab d i).form.width

/-- The state's vectors in a half. -/
abbrev sideOf (c : TCall) (r i : Nat) (d : Driver) : Nat := blocksOf c r * widthOf i d

/-- The number of the job's tasks. -/
abbrev tasksN (c : TCall) (r : Nat) : Nat := taskCount (blocksOf c r) taskBlocks

/-- **These words of the frame**, by offset. -/
def WordsIn (c : TCall) (ws : List (Nat × BitVec 64)) (m : MachineData) : Prop := AllOf (fun p ↦ FW c m p.1 p.2.toNat) ws

/-- The symbols `ss` have the values `ws`, offset by offset. -/
def Vals [Kraken.Labels] (env : Env) : List (Nat × Sym) → List (Nat × BitVec 64) → Prop
  | [], [] => True
  | p :: ss, q :: ws => p.1 = q.1 ∧ p.2.eval env = q.2 ∧ Vals env ss ws
  | _, _ => False

/-- The offsets of `bufWs`. -/
def bufOs : List Nat := [432, 1720, 1016, 1152, 1160, 1168, 1176, 1184, 1192, 1200, 1208]

/-- **The words with the state's buffer**: its vectors, the blocks of a half, the number of columns, the zero vector. -/
def bufWs (c : TCall) (r i : Nat) (d : Driver) : List (Nat × BitVec 64) :=
  [(432, BitVec.ofNat 64 (2 * sideOf c r i d)), (1720, BitVec.ofNat 64 (blocksOf c r)), (1016, BitVec.ofNat 64 (tab d i).cols.length), (1152, 0), (1160, 0), (1168, 0), (1176, 0), (1184, 0), (1192, 0), (1200, 0), (1208, 0)]

/-- The offsets of `cloWs`. -/
def cloOs : List Nat := [704, 712, 720, 728, 736, 744, 752, 760, 768, 776, 1536, 1544, 1552, 1560, 1568, 1576]

/-- **The fold's closure** (704) **and the two halves' chunks** (1536), of the state at `v`. -/
def cloWs (c : TCall) (r i : Nat) (P : Ptrs) (d : Driver) (v : BitVec 64) : List (Nat × BitVec 64) :=
  [(704, tf c.m0 1720), (712, off (recOf P i) 56), (720, tf c.m0 1016), (728, (c.a.bufs.getD i default).slice), (736, BitVec.ofNat 64 (tab d i).cols.length), (744, tf c.m0 1008), (752, tf c.m0 1304), (760, tf c.m0 1488), (768, P.eqr.1),
    (776, BitVec.ofNat 64 d.eqr.size), (1536, v), (1544, BitVec.ofNat 64 (taskBlocks * widthOf i d)), (1552, BitVec.ofNat 64 (sideOf c r i d)), (1560, off v (192 * sideOf c r i d)), (1568, BitVec.ofNat 64 (taskBlocks * widthOf i d)),
    (1576, BitVec.ofNat 64 (sideOf c r i d))]

/-- The offsets of `runWs`. -/
def runOs : List Nat := [528, 1792, 1800, 1808, 1816, 976, 984, 992, 32]

/-- **The closures around it**, the state's address, the number of tasks. -/
def runWs (c : TCall) (r : Nat) (v : BitVec 64) : List (Nat × BitVec 64) :=
  [(528, v), (1792, tf c.m0 1152), (1800, tf c.m0 1016), (1808, tf c.m0 704), (1816, tf c.m0 1536), (976, tf c.m0 1792), (984, tf c.m0 31), (992, tf c.m0 1808), (32, BitVec.ofNat 64 (tasksN c r))]

/-- **The state's buffer `v` is there**: both `Vec`s of `entries`, the words of `bufWs`; the thread holds `xb` besides. -/
structure Buf [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v : BitVec 64) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  ent : Ent c r i g q rs ((v, 384 * sideOf c r i d) :: xb) σ' lines P d sp bytes pv m
  half : FW c m 1008 (2 ^ varAt c.a r)
  large : 0 < blocksOf c r
  align : v.toNat % 64 = 0
  words : WordsIn c (bufWs c r i d) m

/-- **The state's buffer is there** (1709). -/
structure StateBuf [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  buf : Buf c r i g q rs v [] σ' lines P d sp bytes pv m
  args : Args c r i P d m
  rax : reg m .rax = BitVec.ofNat 64 (blocksOf c r)
  rdi : reg m .rdi = BitVec.ofNat 64 (widthOf i d)
  rdx : reg m .rdx = BitVec.ofNat 64 (2 * sideOf c r i d)
  r8 : reg m .r8 = v
  r13 : reg m .r13 = off (recOf P i) 56
  rbx : reg m .rbx = tf c.m0 704

/-- **The job's words** but for the slots and the environment. -/
structure JobW [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v : BitVec 64) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  buf : Buf c r i g q rs v xb σ' lines P d sp bytes pv m
  clo : WordsIn c (cloWs c r i P d v) m
  run : WordsIn c (runWs c r v) m

end

public section

theorem allOf_mk {α : Type} {Q : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, Q a) → AllOf Q l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (.head _), allOf_mk fun a ha ↦ h a (.tail _ ha)⟩

section
variable {c : TCall} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

theorem WordsIn.stay {ws : List (Nat × BitVec 64)} {os : List Nat} (h : WordsIn c ws m) (s : Stay c L bs m m') (hc : clearAll L os = true) (ho : ws.map (·.1) = os) : WordsIn c ws m' :=
  allOf_mk fun _ hp ↦ s.word hc (ho ▸ List.mem_map_of_mem hp) (mem_of_allOf h hp)

/-- A word of the list. -/
theorem WordsIn.at {ws : List (Nat × BitVec 64)} (h : WordsIn c ws m) {o : Nat} {x : BitVec 64} (hp : (o, x) ∈ ws) : FW c m o x.toNat := by
  have := mem_of_allOf h hp
  exact this

end

section
variable [Host] {c : TCall} {k r i : Nat} {g q v : BitVec 64} {rs : List (BitVec 64)} {xb xb' : List (BitVec 64 × Nat)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

/-- **The words at a leaf.** -/
theorem words_in (H : HomeC c) {A : Cut2} {vs : List (BitVec 64)} {rg : List (BitVec 64 × Nat)} {st st' : MachineState} (hrs : A.regions (gh c vs) = frameReg c.m0 :: rg) {lf : Leaf}
    (hl : lf.Holds (A.envAt k (gh c vs) st.data) k st') : ∀ {ss : List (Nat × Sym)} {ws : List (Nat × BitVec 64)}, (ss.all fun p ↦ hasWord A lf.S 0 (p.1 + 8) p.2) = true → Vals (A.envAt k (gh c vs) st.data) ss ws → WordsIn c ws st'.data
  | [], [], _, _ => trivial
  | (o, s) :: ss, (o', x) :: ws, h, ⟨e1, e2, e3⟩ => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain rfl : o = o' := e1
    have h1 := tmpl_word H hrs hl (o := o) (v := s) h.1
    have e2 : s.eval _ = x := e2
    rw [e2] at h1
    exact ⟨h1, words_in H hrs hl h.2 e3⟩

/-- The blocks of the two `Vec`s, among those of `own`. -/
theorem Ent.stay (he : Entry c) (H : HomeC c) (h : Ent c r i g q rs xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ xb') ++ pv.block 1) m')
    (hb : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ bs) (hb' : ∀ b ∈ entBlocks (tab d i).form g q rs, b ∈ bs) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12)
    (hc : (turnClear L && clearAll L [1664, 1672] && clearAll L [224, 384, 392, 480, 488] && clearAll L [2480, 2488, 1120, 1312]) = true := by decide) (hc2 : clearAll L [952, 960, 968, 1256] = true := by decide)
    (hc3 : clearAll L [448, 456, 464, 1488, 1496, 1504, 1512, 1304] = true := by decide) : Ent c r i g q rs xb' σ'' lines' P d sp bytes pv m' :=
  ⟨h.act.stay he H s hk hb h14 h12 hc, h.lin.stay s (fun b hx ↦ hb' b (List.mem_append_left _ (List.mem_append_right _ hx))) hc2,
    h.rights.keep (by rw [h.len]; exact some_same fun b hx ↦ s.blocks.same (hb' b (List.mem_append_left _ (List.mem_append_left _ hx))) le_rfl) fun b hx ↦ s.blocks.same (hb' b (List.mem_append_right _ hx)) le_rfl, h.len, h.clo.stay s hc3⟩

/-- What the thread holds while it builds the state. -/
abbrev ownE (c : TCall) (i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (xb : List (BitVec 64 × Nat)) (P : Ptrs) (d : Driver) (pv : VecHdr) : List (BitVec 64 × Nat) := P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ xb) ++ pv.block 1

omit [Host] in
theorem ownE_base {b : BitVec 64 × Nat} (hb : b ∈ P.blocks c.a.n ++ pv.block 1) : b ∈ ownE c i g q rs xb P d pv := (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)

omit [Host] in
theorem ownE_ent {b : BitVec 64 × Nat} (hb : b ∈ entBlocks (tab d i).form g q rs) : b ∈ ownE c i g q rs xb P d pv := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb))

omit [Host] in
theorem ownE_more {b : BitVec 64 × Nat} (hb : b ∈ xb) : b ∈ ownE c i g q rs xb P d pv := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb))

omit [Host] in
/-- One more block. -/
theorem ownE_cons {b : BitVec 64 × Nat} : (ownE c i g q rs (b :: xb) P d pv).Perm (b :: ownE c i g q rs xb P d pv) := by
  show (P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ b :: xb) ++ pv.block 1).Perm _
  rw [← List.append_assoc, List.append_assoc _ (b :: xb), List.cons_append]
  refine List.perm_middle.trans (.cons _ (.of_eq ?_))
  simp only [ownE, List.append_assoc]

/-- The ranges that the setup of the job may not write. -/
abbrev entClear (L : List (Nat × Nat)) : Bool := turnClear L && clearAll L [1664, 1672] && clearAll L [224, 384, 392, 480, 488] && clearAll L [2480, 2488, 1120, 1312] && clearAll L [952, 960, 968, 1256] &&
  clearAll L [448, 456, 464, 1488, 1496, 1504, 1512, 1304] && clearAll L [1008]

theorem Buf.stay (he : Entry c) (H : HomeC c) (h : Buf c r i g q rs v xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (ownE c i g q rs ((v, 384 * sideOf c r i d) :: xb') P d pv) m')
    (hb : ∀ b ∈ ownE c i g q rs [] P d pv, b ∈ bs) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12) (hc : (entClear L && clearAll L bufOs) = true := by decide) : Buf c r i g q rs v xb' σ'' lines' P d sp bytes pv m' := by
  simp only [entClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := hc
  exact ⟨h.ent.stay he H s hk (fun b hx ↦ hb b (ownE_base hx)) (fun b hx ↦ hb b (ownE_ent hx)) h14 h12 (by simp only [c1, c2, c3, c4, Bool.and_self]) c5 c6, s.word c7 (.head _) h.half, h.large, h.align, h.words.stay s c8 rfl⟩

theorem JobW.stay (he : Entry c) (H : HomeC c) (h : JobW c r i g q rs v xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (ownE c i g q rs ((v, 384 * sideOf c r i d) :: xb') P d pv) m')
    (hb : ∀ b ∈ ownE c i g q rs [] P d pv, b ∈ bs) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12) (hc : (entClear L && clearAll L bufOs && clearAll L cloOs && clearAll L runOs) = true := by decide) :
    JobW c r i g q rs v xb' σ'' lines' P d sp bytes pv m' := by
  simp only [Bool.and_eq_true] at hc
  exact ⟨h.buf.stay he H s hk hb h14 h12 (by simp only [entClear, hc.1.1, Bool.and_eq_true, and_self]), h.clo.stay s hc.1.2 rfl, h.run.stay s hc.2 rfl⟩

end

end

#guard_axioms JobW.stay
#guard_axioms words_in

end ProverAsm.Bus.X64.Table.Prove.Msg
