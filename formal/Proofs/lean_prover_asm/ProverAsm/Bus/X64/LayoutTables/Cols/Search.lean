module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Test

/-!
# `cols`' `try_map`: the searches

An instance's searches (`Inst`): for each name `s`, the head, byte loop and test cuts at its directives, with its
registers and words. Given each cut's walk and check (`Walks`), from the first search's head the run returns with
`ColsPost` (`searches`): the byte loop ends (`bytes_loop`, by the bytes left), a search ends (`search`, by the
columns left), the searches end (by the names left).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- Each search's walks and their checks. -/
def Walks (I : Inst) (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) : Prop :=
  ∀ s < I.n, (∃ lv, run code jt cuts (I.hI s) (I.H s).S = some lv ∧ headOk s (I.H s) (I.B s) (I.Z s) lv = true) ∧
    (∃ lv, run code jt cuts (I.bI s) (I.B s).S = some lv ∧ bytesOk s (I.B s) (I.B s) (I.T s) lv = true) ∧
    (∃ lv, run code jt cuts (I.tI s) (I.T s).S = some lv ∧ testOk I.F I.n s (I.T s) (I.H s) (I.H (s + 1)) lv = true) ∧
    ∃ lv, run code jt cuts (I.zI s) (I.Z s).S = some lv ∧ testOk I.F I.n s (I.Z s) (I.H s) (I.H (s + 1)) lv = true

section
variable [Host] {k S : Nat} {cs ns : List String} {pc pn : List (BitVec 64)} {m0 : MachineData}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {I : Inst}

/-- The return, with `cols`' postcondition. -/
def Done (S : Nat) (cs ns : List String) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ColsPost S cs ns m0 st.data

/-- **The byte loop ends** at the test. -/
theorem bytes_loop (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hF : I.F ≤ S) (hn : ns.length = I.n)
    (hn9 : I.n ≤ 9) (hW : Walks I code jt cuts) {s : Nat} (hs : s < I.n) :
    ∀ m (g : Nat → BitVec 64) (st : MachineState),
      min (colOf cs g).utf8ByteSize (ns.getD s "").utf8ByteSize - (g 55).toNat = m →
      At2 k m0 I.F NoOut NoH (I.B s) (PB I.F cs ns pc pn m0 s) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ g', g' 50 = g 50 ∧
        At2 k m0 I.F NoOut NoH (I.T s) (PT I.F cs ns pn m0 s) g' st') st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g st hm hA
    obtain ⟨lv, hw, hok⟩ := (hW s hs).2.1
    refine Eventually.bind (bytes_step hp hpre hF hn hn9 hw hok hA) fun st' h => ?_
    obtain ⟨g', h50, h⟩ := h
    rcases h with ⟨hA', h55⟩ | hA'
    · have hc : colOf cs g' = colOf cs g := by unfold colOf; rw [h50]
      have hlt := hA'.p.2.2.2.2.2.1
      rw [hc] at hlt
      refine Eventually.mono (ih _ ?_ g' st' rfl hA') fun st'' ⟨g'', h50', h⟩ => ⟨g'', h50'.trans h50, h⟩
      rw [hc]
      omega
    · exact .done _ ⟨g', h50, hA'⟩

/-- **A search ends**: at the return, or at the next name's search. -/
theorem search (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hF : I.F ≤ S) (hn : ns.length = I.n)
    (hn9 : I.n ≤ 9) (hW : Walks I code jt cuts) {s : Nat} (hs : s < I.n) :
    ∀ m (g : Nat → BitVec 64) (st : MachineState), cs.length - (g 50).toNat = m →
      At2 k m0 I.F NoOut NoH (I.H s) (PH I.F cs ns pn m0 s) g st →
      Eventually (step1 Host.exe) (fun st' => Done S cs ns m0 st' ∨ ∃ g', s + 1 < I.n ∧
        At2 k m0 I.F NoOut NoH (I.H (s + 1)) (PH I.F cs ns pn m0 (s + 1)) g' st') st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g st hm hA
    obtain ⟨⟨lh, hwh, hokh⟩, ⟨lb, hwb, hokb⟩, ⟨lt, hwt, hokt⟩, ⟨lz, hwz, hokz⟩⟩ := hW s hs
    have hi := hA.p.2.1.2.1
    -- from a test, with column `g 50`
    have hT : ∀ {it : Nat} {rT : List (Reg64 × Sym)} {wT : List Write} {lt : List Leaf},
        run code jt cuts it (testC I.F I.n it rT wT).S = some lt →
        testOk I.F I.n s (testC I.F I.n it rT wT) (I.H s) (I.H (s + 1)) lt = true →
        ∀ g' st', g' 50 = g 50 → At2 k m0 I.F NoOut NoH (testC I.F I.n it rT wT) (PT I.F cs ns pn m0 s) g' st' →
        Eventually (step1 Host.exe) (fun st' => Done S cs ns m0 st' ∨ ∃ g', s + 1 < I.n ∧
          At2 k m0 I.F NoOut NoH (I.H (s + 1)) (PH I.F cs ns pn m0 (s + 1)) g' st') st' :=
      fun hwt hokt g' st' h50 hA' =>
      Eventually.bind (test_step hp hpre hF hn hn9 hwt hokt hA') fun st'' h => by
        rcases h with h | ⟨g'', ⟨hA'', h50''⟩ | ⟨hs1, hA''⟩⟩
        · exact .done _ (.inl h)
        · have hi'' := hA''.p.2.1.2.1
          rw [h50] at h50''
          exact ih _ (by rw [← hm]; omega) g'' st'' rfl hA''
        · exact .done _ (.inr ⟨g'', hs1, hA''⟩)
    refine Eventually.bind (head_step hp hpre hF hn hn9 hwh hokh hA) fun st' ⟨g', h50, h⟩ => ?_
    rcases h with ⟨hA', -⟩ | hA'
    · exact Eventually.bind (bytes_loop hp hpre hF hn hn9 hW hs _ g' st' rfl hA') fun st'' ⟨g'', h50', hA''⟩ =>
        hT hwt hokt g'' st'' (h50'.trans h50) hA''
    · exact hT hwz hokz g' st' h50 hA'

/-- **The searches end** at the return. -/
theorem searches (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hF : I.F ≤ S) (hn : ns.length = I.n)
    (hn9 : I.n ≤ 9) (hW : Walks I code jt cuts) :
    ∀ m s (g : Nat → BitVec 64) (st : MachineState), I.n - s = m → s < I.n →
      At2 k m0 I.F NoOut NoH (I.H s) (PH I.F cs ns pn m0 s) g st →
      Eventually (step1 Host.exe) (Done S cs ns m0) st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s g st hm hs hA
    refine Eventually.bind (search hp hpre hF hn hn9 hW hs _ g st rfl hA) fun st' h => ?_
    rcases h with h | ⟨g', hs1, hA'⟩
    · exact .done _ h
    · exact ih _ (by omega) (s + 1) g' st' rfl hs1 hA'

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
