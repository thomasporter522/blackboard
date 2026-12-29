

let tiles = new Map<number, string>();
tiles.set(14, 'imp1');
tiles.set(24, 'imp2');
tiles.set(34, 'imp3');
tiles.set(44, 'imp4');
tiles.set(45, 'imp5');
tiles.set(53, 'andc');
tiles.set(64, 'anda');
tiles.set(55, 'orc');
tiles.set(65, 'ora');
tiles.set(74, 'orimplies');

function clicki(i) {
    location.href='?level='+tiles.get(i);
}

function classNamei(i) {
    if(tiles.has(i)) return "visible"
    return "invisible"
}

function ndivs(n) {
    var re = [];
    for(let i = 0; i < n; i ++) {
        re.push(<div key={i} onClick={_ => clicki(i)} className={classNamei(i)}></div>)
    }
    return re
}


function LevelScreen() : React.JSX.Element {
  return (<>
      <div className="main">
        <div className="container">
          {ndivs(300)}
        </div>
      </div>
      </>
  )
}

export default LevelScreen